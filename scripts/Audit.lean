module

import all MuonMargin.Amplification
import all MuonMargin.Components
import all MuonMargin.Diagonal
import all MuonMargin.DiagonalMatrix
import all MuonMargin.Geometry
import all MuonMargin.Growth
import all MuonMargin.Loss
import all MuonMargin.Model
import all MuonMargin.Obstruction
import all MuonMargin.Results
import all MuonMargin.Scalar
import all MuonMargin.Schedules
import all MuonMargin.Selection
import all MuonMargin.Sharpness
import all MuonMargin.Spectral
import all MuonMargin.Training
import all MuonMargin.WidthRatio
import all MuonMargin.Polynomial
import all MuonMargin.FixedPoint
import all MuonMargin.PolynomialTraining
import all MuonMargin.Recovery
import all MuonMargin.RecoverySchedules
import all MuonMargin.FourCycle
import all MuonMargin.JordanCycle
import all MuonMargin.JordanPartition
import all MuonMargin.JordanCycles
import all MuonMargin.JordanBasin
import all MuonMargin.JordanLimits
import all MuonMargin.OrbitMeans
import all MuonMargin.Feedback
import all MuonMargin.NullLevels
import all MuonMargin.Preparation
import all MuonMargin.AnalyticGradient
import all MuonMargin.StartRegular
import all MuonMargin.RegularFeedback
import all MuonMargin.JordanRecovery
import all MuonMargin.CenteredDraws
import all MuonMargin.DrawBounds
import all MuonMargin.FiniteDraws
import all MuonMargin.FiniteMenu
import all MuonMargin.FixedPreparation
import all MuonMargin.JordanPrescribed
import all MuonMargin.MatrixPolynomial
import all MuonMargin.MeanError
import all MuonMargin.PathRates
import all MuonMargin.PhaseLaw
import all MuonMargin.Prescribed
import all MuonMargin.PrescribedClock
import all MuonMargin.PrescribedRates
import all MuonMargin.StageClock
import all MuonMargin.StageMenu
import all MuonMargin.StagePlan
import all MuonMargin.StageWord
import all MuonMargin.TrialAverage
import all MuonMargin.BackwardTrapping
import all MuonMargin.PointwiseMenu
import all MuonMargin.ResidueDrift
import all MuonMargin.SpatialPhases
import all MuonMargin.Accumulated
import all MuonMargin.JordanSensitivity
import all MuonMargin
import all Solution
import Lean.Util.CollectAxioms

open Lean

/-! Check the axiom dependencies of every project declaration, including private helpers. -/

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  if modules.contains `Challenge then
    throwError "Solution imports the challenge"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := modules[idx.toNat]!
      if mod == `Solution || Name.isPrefixOf `MuonMargin mod then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected axiom {ax}"
        count := count + 1
        if info.isTheorem then theorems := theorems + 1
  if theorems == 0 then throwError "No project theorems were found"
  logInfo m!"Checked {count} project declarations, including {theorems} theorems."
