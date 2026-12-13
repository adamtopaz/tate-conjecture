module

public import Tate.IntegralTate
public import OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremG
import OAI.NumberTheory.Transcendence.Groups.RSys.Equation
import OAI.NumberTheory.Transcendence.MumfordTate.F.Classes
import OAI.NumberTheory.Transcendence.MumfordTate.G.Assembly
import OAI.NumberTheory.Transcendence.MumfordTate.G.Established
import OAI.NumberTheory.Transcendence.MumfordTate.G.Height
import OAI.NumberTheory.Transcendence.MumfordTate.G.Hodge
import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.G.Results
import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSStatic
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ActualProof
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FHorizontal
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Field
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IGlobal
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.MCorner
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Number
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PanEnd
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RLimit
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Rational
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Spread
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# The period comparison inputs for Tate

Use the proof terms of the pinned OpenAI assembly for the specialization
theorem, Theorem G, and the étale Tate line. Each private theorem applies
one upstream proof step to its prerequisites. The intermediate names are
local to this file so the original upstream aggregate can coexist with it.

This follows the dependency order in `Proofs.GeometricPeriodSystems`,
`Proofs.PeriodComparisonEstimates`, `Proofs.PeriodComparison` and
`Proofs.ComparisonAndExponentials`, leaving out unrelated theorems.
-/

namespace Tate.Inputs

open OAI.NumberTheory.Transcendence

private theorem basics :
    MumfordTate.Spec.Basics :=
  @MumfordTate.Spec.Basics.assemblyStep
    (@MumfordTate.ArchTheory.assembled)
    (@ArtinKit.assembled)
    (@Cell.Frames.Existence.assembled)
    (@EtCellContinuous.assembled.{0})
    (@EtFinite.assembled)

private theorem ivhsLine.{u} :
    MumfordTate.H.IVHS.LineTheorem.{u} :=
  @MumfordTate.H.IVHS.LineTheorem.assemblyStep.{u}
    (@Geo.HodgeComparison.assembled)
    (@LogFam.DiskTheorem.assembled)
    (@LogFam.EvalFacts.assembled)

private theorem profiles :
    MumfordTate.Spec.Profiles :=
  @MumfordTate.Spec.Profiles.assemblyStep
    (@ArtinKit.assembled)
    (@EtCellPBC.assembled.{0})
    (@Betti.StiffGeometry.assembled)
    (@SmoothGeneric.assembled)
    (@MumfordTate.ArchTateTheory.assembled)
    (@MumfordTate.HodgePolar.assembled)
    (@Geo.Mixed.assembled)
    (@ivhsLine.{0})

private theorem mtInterpretation :
    MumfordTate.G.MTInterpretation :=
  @MumfordTate.G.MTInterpretation.assemblyStep

private theorem tensorEquations :
    Groups.TensorEquationTheorem :=
  @Groups.TensorEquationTheorem.assemblyStep

private theorem results :
    MumfordTate.G.ResultsTheorem :=
  @MumfordTate.G.ResultsTheorem.assemblyStep
    (@mtInterpretation)
    (@Groups.Chevalley.assembled)
    (@Groups.StructureTheory.assembled)
    (@tensorEquations)

private theorem establishedResults :
    MumfordTate.G.EstablishedResults :=
  @MumfordTate.G.EstablishedResults.assemblyStep
    (@MumfordTate.G.EstablishedComparison.assembled)
    (@results)

private theorem heightClaim :
    MumfordTate.G.HeightClaim :=
  @MumfordTate.G.HeightClaim.assemblyStep
    (@Arith.FiniteTransfer.assembled)

private theorem establishedHeight :
    MumfordTate.G.EstablishedHeight :=
  @MumfordTate.G.EstablishedHeight.assemblyStep
    (@MumfordTate.G.EstablishedComparison.assembled)
    (@MumfordTate.D.Claim.assembled)
    (@heightClaim)

private theorem classTheorem :
    MumfordTate.F.ClassTheorem :=
  @MumfordTate.F.ClassTheorem.assemblyStep
    (@Groups.Chevalley.assembled)
    (@Groups.StructureTheory.assembled)

private theorem established :
    MumfordTate.G.EstablishedTheorem :=
  @MumfordTate.G.EstablishedTheorem.assemblyStep
    (@MumfordTate.G.EstablishedInputs.assembled)
    (@establishedResults)
    (@establishedHeight)
    (@classTheorem)

private theorem model :
    MumfordTate.G.ModelTheorem :=
  @MumfordTate.G.ModelTheorem.assemblyStep
    (@MumfordTate.G.ModelReady.assembled)
    (@established)

private theorem actualSystems :
    MumfordTate.ActualSystems.Theorem :=
  @MumfordTate.ActualSystems.Theorem.assemblyStep
    (@MumfordTate.SysTheory.assembled)
    (@MumfordTate.FrameRule.Reduction.assembled)

public theorem theoremG :
    MumfordTate.G.TheoremG :=
  @MumfordTate.G.TheoremG.assemblyStep
    (@Deep.AbsoluteComparison.assembled)
    (@model)
    (@actualSystems)

private theorem numberFieldBase :
    MumfordTate.Spec.NFBase :=
  @MumfordTate.Spec.NFBase.assemblyStep
    (@basics)
    (@theoremG)

private theorem cornerExtension :
    MumfordTate.Spec.CornerExtension :=
  @MumfordTate.Spec.CornerExtension.assemblyStep

private theorem rayControl :
    MumfordTate.Spec.RayControl :=
  @MumfordTate.Spec.RayControl.assemblyStep

private theorem rayTheorem :
    MumfordTate.Spec.RayTheorem :=
  @MumfordTate.Spec.RayTheorem.assemblyStep
    (@rayControl)

private theorem cornerBound :
    MumfordTate.Spec.CornerBound :=
  @MumfordTate.Spec.CornerBound.assemblyStep
    (@rayTheorem)

private theorem localCDK :
    MumfordTate.Spec.LocalCDK :=
  @MumfordTate.Spec.LocalCDK.assemblyStep
    (@cornerExtension)
    (@cornerBound)

private theorem globalCDK :
    MumfordTate.Spec.GlobalCDK :=
  @MumfordTate.Spec.GlobalCDK.assemblyStep
    (@localCDK)

private theorem panorama :
    MumfordTate.Spec.Panorama :=
  @MumfordTate.Spec.Panorama.assemblyStep
    (@Groups.Chevalley.assembled)
    (@Groups.StructureTheory.assembled)
    (@globalCDK)

private theorem rationalCase :
    MumfordTate.Spec.RationalCase :=
  @MumfordTate.Spec.RationalCase.assemblyStep
    (@basics)
    (@profiles)
    (@numberFieldBase)
    (@panorama)

public theorem specialization :
    MumfordTate.Spec.Specialization :=
  @MumfordTate.Spec.Specialization.assemblyStep
    (@basics)
    (@rationalCase)
    (@Groups.StructureTheory.assembled)

public theorem etTate :
    MumfordTate.EtTate :=
  @MumfordTate.EtTate.assemblyStep
    (@ArtinKit.assembled)

end Tate.Inputs
