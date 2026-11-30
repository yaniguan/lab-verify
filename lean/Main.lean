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
  | _ =>
    (false, "REJECT\tmcp\tinvalid_tsv_command\texpected MCP or HW TSV line")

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
