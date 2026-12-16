import LabVerifyLean

private def cleanStr (s : String) : String :=
  s.trimAscii.toString

private def parseBoolFlag (s : String) : Option Bool :=
  match cleanStr s with
  | "1" | "true" => some true
  | "0" | "false" => some false
  | _ => none

private def parseIntField (s : String) : Option Int :=
  (cleanStr s).toInt?

private def parseNatField (s : String) : Option Nat :=
  (cleanStr s).toNat?

private def evalHwFields (rest : List String) : Bool × String :=
  match rest with
  | [fFin, fCal, fOp, fTip, fDrop, fWet,
     fVol, fPMin, fPMax, fPCur, fWAv, fWCur, fWMax, fMix,
     fChem, fTemp, fTMin, fTMax, fPres, fPrMin, fPrMax, fCur, fCurMax,
     fSqlMcp, fNow, fHb, fStale] =>
    match parseBoolFlag fFin, parseBoolFlag fCal, parseNatField fOp,
          parseBoolFlag fTip, parseBoolFlag fDrop, parseBoolFlag fWet,
          parseIntField fVol, parseIntField fPMin, parseIntField fPMax, parseIntField fPCur,
          parseIntField fWAv, parseIntField fWCur, parseIntField fWMax, parseIntField fMix,
          parseNatField fChem,
          parseIntField fTemp, parseIntField fTMin, parseIntField fTMax,
          parseIntField fPres, parseIntField fPrMin, parseIntField fPrMax,
          parseIntField fCur, parseIntField fCurMax,
          parseBoolFlag fSqlMcp,
          parseIntField fNow, parseIntField fHb, parseIntField fStale with
    | some bFin, some bCal, some nOp,
      some bTip, some bDrop, some bWet,
      some iVol, some iPMin, some iPMax, some iPCur,
      some iWAv, some iWCur, some iWMax, some iMix,
      some nChem,
      some iTemp, some iTMin, some iTMax,
      some iPres, some iPrMin, some iPrMax,
      some iCur, some iCurMax,
      some bSqlMcp,
      some iNow, some iHb, some iStale =>
      let pkt : LabVerifyLean.HardwareInterlockPacket :=
        { inputsFinite := bFin
          axesCalibrated := bCal
          opKind := nOp
          tipAttached := bTip
          tipDroppedSensor := bDrop
          allowWetDrop := bWet
          volumePermilleUl := iVol
          pipMinPermilleUl := iPMin
          pipMaxPermilleUl := iPMax
          pipCurrentPermilleUl := iPCur
          wellAvailPermilleUl := iWAv
          wellCurrentPermilleUl := iWCur
          wellMaxPermilleUl := iWMax
          mixCycles := iMix
          chemCombinedMask := nChem
          tempPermilleC := iTemp
          tempMinPermilleC := iTMin
          tempMaxPermilleC := iTMax
          pressurePermilleKpa := iPres
          pressureMinPermilleKpa := iPrMin
          pressureMaxPermilleKpa := iPrMax
          motorCurrentPermilleMa := iCur
          motorCurrentMaxPermilleMa := iCurMax
          sqlAndMcpOk := bSqlMcp
          nowMs := iNow
          lastHeartbeatMs := iHb
          maxStaleMs := iStale }
      match LabVerifyLean.checkHardwareInterlock pkt with
      | .allow => (true, "OK\thw\tALLOW\tmatch")
      | .safeHold v => (false, s!"HOLD\thw\tSAFE_HOLD\t{v.rule}\t{v.detail}")
      | .block v => (false, s!"REJECT\thw\tBLOCK\t{v.rule}\t{v.detail}")
    | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      (false, "REJECT\thw\tinvalid_tsv_fields\tmalformed integer or boolean field in HW TSV line")
  | _ =>
    (false, "REJECT\thw\tinvalid_tsv_arity\texpected 28-column HW TSV line")

private def parseNatListPlus (s : String) : Option (List Nat) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then
    some []
  else
    (c.splitOn "+").mapM parseNatField

private def parseNatListComma (s : String) : Option (List Nat) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then
    some []
  else
    (c.splitOn ",").mapM parseNatField

private def parseWellDeltas (s : String) : Option (List LabVerifyLean.WellDelta) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then
    some []
  else
    (c.splitOn "+").mapM (fun item =>
      match item.splitOn ":" with
      | [wStr, dStr] =>
        match parseNatField wStr, parseIntField dStr with
        | some wid, some dv => some { wellId := wid, deltaVolNl := dv }
        | _, _ => none
      | _ => none)

private def parseWellsSpec (s : String) : Option (List LabVerifyLean.WellSpec) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then
    some []
  else
    (c.splitOn ";").mapM (fun item =>
      match item.splitOn "," with
      | [wStr, initStr, capStr] =>
        match parseNatField wStr, parseIntField initStr, parseIntField capStr with
        | some wid, some initV, some capV =>
          some { wellId := wid, initVolNl := initV, capVolNl := capV }
        | _, _, _ => none
      | _ => none)

private def parseNodesSpec (s : String) : Option (List LabVerifyLean.ProtocolStepNode) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then
    some []
  else
    (c.splitOn ";").mapM (fun item =>
      match item.splitOn "," with
      | [idStr, opStr, rStr, wStr, dStr, durStr,
         nTipStr, nCapStr, nSealStr, tipStr, capStr, sealStr, thawStr] =>
        match parseNatField idStr,
              (parseNatField opStr).bind LabVerifyLean.StepOp.ofCode,
              parseNatListPlus rStr,
              parseNatListPlus wStr,
              parseWellDeltas dStr,
              parseNatField durStr,
              parseBoolFlag nTipStr,
              parseBoolFlag nCapStr,
              parseBoolFlag nSealStr,
              parseBoolFlag tipStr,
              parseBoolFlag capStr,
              parseBoolFlag sealStr,
              parseBoolFlag thawStr with
        | some sid, some op, some rs, some ws, some ds, some dur,
          some nTip, some nCap, some nSeal, some tipM, some capO, some sealC, some thawR =>
          let netDelta := ds.foldl (fun acc d => acc + (if d.deltaVolNl > 0 then d.deltaVolNl else 0)) 0
          some { stepId := sid
                 op := op
                 reads := rs
                 writes := ws
                 wellDeltas := ds
                 deltaVolNl := netDelta
                 durationS := dur
                 needsTip := nTip
                 needsOpenCap := nCap
                 needsSealed := nSeal
                 tipMounted := tipM
                 capOpen := capO
                 containerSealed := sealC
                 reagentThawed := thawR }
        | _, _, _, _, _, _, _, _, _, _, _, _, _ => none
      | _ => none)

private def parseEdgesSpec (s : String) : Option (List LabVerifyLean.DagEdge) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then
    some []
  else
    (c.splitOn ";").mapM (fun item =>
      match item.splitOn "," with
      | [srcStr, dstStr, minStr, maxStr] =>
        let maxOpt? : Option (Option Nat) :=
          let mc := cleanStr maxStr
          if mc.isEmpty || mc == "_" then some none
          else (parseNatField mc).map some
        match parseNatField srcStr, parseNatField dstStr, parseNatField minStr, maxOpt? with
        | some u, some v, some minL, some maxO =>
          some { src := u, dst := v, minLagS := minL, maxLagSOpt := maxO }
        | _, _, _, _ => none
      | _ => none)

private def parseNatPairsSpec (s : String) : Option (List (Nat × Nat)) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then
    some []
  else
    (c.splitOn ";").mapM (fun item =>
      match item.splitOn ":" with
      | [kStr, vStr] =>
        match parseNatField kStr, parseNatField vStr with
        | some k, some v => some (k, v)
        | _, _ => none
      | _ => none)

private def evalDagFields (rest : List String) : Bool × String :=
  match rest with
  | [vagueStr, rulesStr, sharedStr, wellsStr, nodesStr, edgesStr, ranksStr, startsStr] =>
    match parseBoolFlag vagueStr,
          parseBoolFlag rulesStr,
          parseNatListComma sharedStr,
          parseWellsSpec wellsStr,
          parseNodesSpec nodesStr,
          parseEdgesSpec edgesStr,
          parseNatPairsSpec ranksStr,
          parseNatPairsSpec startsStr with
    | some noVague, some rulesOk, some sharedWs, some wells,
      some nodes, some edges, some rankPs, some startPs =>
      let dag : LabVerifyLean.ProtocolDAGCheck :=
        { nodes := nodes
          edges := edges
          wells := wells
          sharedSourceWells := sharedWs
          rankPairs := rankPs
          startPairs := startPs
          noUnresolvedVague := noVague
          rulesCompliant := rulesOk }
      match LabVerifyLean.verifyProtocolDAG dag with
      | none => (true, "OK\tdag\tALLOW\tmatch")
      | some v => (false, s!"REJECT\tdag\tBLOCK\t{v.rule}\t{v.detail}")
    | _, _, _, _, _, _, _, _ =>
      (false, "REJECT\tdag\tinvalid_tsv_fields\tmalformed field in DAG TSV line")
  | _ =>
    (false, "REJECT\tdag\tinvalid_tsv_arity\texpected 9-column DAG TSV line")

private def parseStrListComma (s : String) : List String :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then []
  else (c.splitOn ",").map cleanStr |>.filter (fun x => !x.isEmpty)

private def parseOptStr (s : String) : Option String :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then none else some c

private def parseOptNat (s : String) : Option (Option Nat) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then some none
  else (parseNatField c).map some

private def parseFuzzyTrap (s : String) : Option LabVerifyLean.FuzzyVal :=
  match (cleanStr s).splitOn ":" with
  | [aS, bS, cS, dS] =>
    match parseIntField aS, parseIntField bS, parseIntField cS, parseIntField dS with
    | some a, some b, some c, some d =>
      some { suppLo := a, coreLo := b, coreHi := c, suppHi := d, label := "tsv" }
    | _, _, _, _ => none
  | _ => none

private def parseOptFuzzyTrap (s : String) : Option (Option LabVerifyLean.FuzzyVal) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then some none
  else (parseFuzzyTrap c).map some

private def parseFuzzyWellsSpec (s : String) : Option (List LabVerifyLean.FuzzyWellSpec) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then some []
  else
    (c.splitOn ";").mapM (fun item =>
      match item.splitOn "," with
      | [wS, initS, deadS, capS] =>
        match parseNatField wS, parseIntField initS, parseIntField deadS, parseIntField capS with
        | some wid, some initV, some deadV, some capV =>
          some { wellId := wid, initVolNl := initV, deadVolNl := deadV, capVolNl := capV }
        | _, _, _, _ => none
      | _ => none)

private def parseFuzzyWellDeltas (s : String) : Option (List LabVerifyLean.FuzzyWellDelta) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then some []
  else
    (c.splitOn "+").mapM (fun item =>
      match item.splitOn "@" with
      | [wS, trapS, tolS] =>
        match parseNatField wS, parseFuzzyTrap trapS, parseIntField tolS with
        | some wid, some fv, some tol =>
          some { wellId := wid, deltaVolNl := fv, pipTolNl := tol }
        | _, _, _ => none
      | _ => none)

private def parseFuzzyNodesSpec (s : String) : Option (List LabVerifyLean.FuzzyDagNode) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then some []
  else
    (c.splitOn ";").mapM (fun item =>
      match item.splitOn "," with
      | [idS, opS, rS, wS, dS, durS, hygS, evWS, evRS, sensS] =>
        match parseNatField idS,
              (parseNatField opS).bind LabVerifyLean.StepOp.ofCode,
              parseNatListPlus rS,
              parseNatListPlus wS,
              parseFuzzyWellDeltas dS,
              parseFuzzyTrap durS,
              (parseNatField hygS).bind LabVerifyLean.HygieneState.ofCode,
              parseOptNat evWS,
              parseIntField evRS with
        | some sid, some op, some rs, some ws, some ds, some dur, some hyg, some evW, some evR =>
          some { stepId := sid
                 op := op
                 reads := rs
                 writes := ws
                 wellDeltas := ds
                 durationS := dur
                 hygieneState := hyg
                 evapWellIdOpt := evW
                 evapNlPerHour := evR
                 sensorIdRequired := parseOptStr sensS }
        | _, _, _, _, _, _, _, _, _ => none
      | _ => none)

private def parseFuzzyEdgesSpec (s : String) : Option (List LabVerifyLean.FuzzyDagEdge) :=
  let c := cleanStr s
  if c.isEmpty || c == "_" then some []
  else
    (c.splitOn ";").mapM (fun item =>
      match item.splitOn "," with
      | [srcS, dstS, minS, maxS] =>
        match parseNatField srcS, parseNatField dstS, parseFuzzyTrap minS, parseOptFuzzyTrap maxS with
        | some u, some v, some minFv, some maxOpt =>
          some { src := u, dst := v, minLagS := minFv, maxLagSOpt := maxOpt }
        | _, _, _, _ => none
      | _ => none)

private def evalFuzzyDagFields (rest : List String) : Bool × String :=
  match rest with
  | [sensStr, sharedStr, wellsStr, nodesStr, edgesStr, ranksStr, startsStr] =>
    match parseNatListComma sharedStr,
          parseFuzzyWellsSpec wellsStr,
          parseFuzzyNodesSpec nodesStr,
          parseFuzzyEdgesSpec edgesStr,
          parseNatPairsSpec ranksStr,
          parseNatPairsSpec startsStr with
    | some sharedWs, some wells, some nodes, some edges, some rankPs, some startPs =>
      let fdag : LabVerifyLean.FuzzyProtocolDAG :=
        { nodes := nodes
          edges := edges
          wells := wells
          sharedSourceWells := sharedWs
          rankPairs := rankPs
          startPairs := startPs
          availableSensors := parseStrListComma sensStr }
      match LabVerifyLean.verifyFuzzyProtocolDAG fdag with
      | .necessarilySafe slack =>
        (true, s!"OK\tfdag\tNECESSARILY_SAFE\t{slack}")
      | .coreSafeNeedsNarrowing rule _ =>
        (true, s!"OK\tfdag\tCORE_SAFE_NEEDS_NARROWING\t{rule}")
      | .epistemicSensorRequired sid stepId =>
        (false, s!"REJECT\tfdag\tEPISTEMIC_SENSOR_REQUIRED\t{sid}\t{stepId}")
      | .necessarilyUnsafe v =>
        (false, s!"REJECT\tfdag\tNECESSARILY_UNSAFE\t{v.rule}\t{v.detail}")
    | _, _, _, _, _, _ =>
      (false, "REJECT\tfdag\tinvalid_tsv_fields\tmalformed field in FDAG TSV line")
  | _ =>
    (false, "REJECT\tfdag\tinvalid_tsv_arity\texpected 8-column FDAG TSV line")

private def evalTsvLine (line : String) : Bool × String :=
  let trimmed := (line.trimAsciiEnd).toString
  let fields := trimmed.splitOn "\t"
  match fields with
  | ["MCP", tokEpStr, curEpStr, proofStr, frontStr, supStr] =>
    match (cleanStr tokEpStr).toNat?, (cleanStr curEpStr).toNat?,
          parseBoolFlag proofStr, parseBoolFlag frontStr, parseBoolFlag supStr with
    | some tokEp, some curEp, some proofOk, some isFront, some supOk =>
      let env : LabVerifyLean.McpHardwareEnvelope :=
        { tokenEpoch := tokEp
          currentDeckEpoch := curEp
          leanProofValid := proofOk
          isFrontierException := isFront
          humanSupervisorSign := supOk }
      match LabVerifyLean.checkMcpHardwareCall env with
      | none => (true, "OK\tmcp\tauthorized")
      | some v => (false, s!"REJECT\tmcp\t{v.rule}\t{v.detail}")
    | _, _, _, _, _ =>
      (false, "REJECT\tmcp\tinvalid_tsv_fields\tmalformed integer or boolean field in MCP TSV line")
  | "HW" :: rest => evalHwFields rest
  | "DAG" :: rest => evalDagFields rest
  | "FDAG" :: rest => evalFuzzyDagFields rest
  | _ =>
    (false, "REJECT\tmcp\tinvalid_tsv_command\texpected MCP, HW, DAG, or FDAG TSV line")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--batch-tsv"] =>
    let stdin ← IO.getStdin
    let input ← stdin.readToEnd
    let rawLines := input.splitOn "\n"
      |>.map cleanStr
      |>.filter (fun s => !s.isEmpty)
    if rawLines.isEmpty then
      IO.println "REJECT\tmcp\tempty_batch\tno TSV lines provided"
      return 1
    let mut allOk := true
    for ln in rawLines do
      let (ok, msg) := evalTsvLine ln
      IO.println msg
      if !ok then
        allOk := false
    return if allOk then 0 else 1
  | ["--self-check"] =>
    IO.println "OK\tself_check\tLabVerifyLean"
    return 0
  | _ =>
    IO.eprintln "Usage: lab-verify-lean [--batch-tsv | --self-check]"
    return 2
