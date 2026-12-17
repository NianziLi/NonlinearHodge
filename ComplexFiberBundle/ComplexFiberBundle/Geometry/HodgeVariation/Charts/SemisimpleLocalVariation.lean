import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleAtlasReconstruction

/-! # Local data of a marked semisimple variation on its smooth locus

The Betti coordinate is specified only as a germ. The comparison, metric
and gauge spaces can vary between charts. In particular the family need
not admit a global product marking.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1600000

universe u v

variable {S : ComplexManifold.{u}}

abbrev NativeVertical (D : HiggsMorphisms.Object S) (x : D.total.carrier) :=
  TangentSequence.Vertical (E := D.total.model) (B := S.model) D.projection x

abbrev NativeLift (D : HiggsMorphisms.Object S) (x : D.total.carrier) :=
  Splittings.Splitting ((TangentSequence.projection (E := D.total.model) (B := S.model)
    D.projection x).restrictScalars ℝ)

def baseOrigin (D : HiggsMorphisms.Object S) (x : D.total.carrier) : S.model :=
  chartAt S.model (D.projection x) (D.projection x)

/-- The data used at one smooth point. The last identity identifies the
Kodaira–Spencer field in the Dolbeault coordinates, before transport to
the flat marking. -/
structure LocalVariation (D : HiggsMorphisms.Object S) (x : D.total.carrier) where
  W : Type v
  V : Type v
  H : Type v
  K : Type v
  Z : Type v
  [wn : NormedAddCommGroup W]
  [wc : NormedSpace ℂ W]
  [wr : NormedSpace ℝ W]
  [wt : IsScalarTower ℝ ℂ W]
  [vn : NormedAddCommGroup V]
  [vi : InnerProductSpace ℝ V]
  [hn : NormedAddCommGroup H]
  [hc : NormedSpace ℂ H]
  [kn : NormedAddCommGroup K]
  [kc : NormedSpace ℂ K]
  [zn : AddCommGroup Z]
  [zc : Module ℂ Z]
  a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W
  hx : x ∈ a.chart.source
  energy : S.model × V → ℝ
  q : S.model → H × K → W
  transition : S.model → W → V
  field : S.model → S.model → W → W
  y : H × K
  model : SmoothChartAt energy q transition field Z (baseOrigin D x) y
  betti : D.total.carrier → V
  regular : MDifferentiableAt 𝓘(ℝ,D.total.model) 𝓘(ℝ,V) betti x
  anchor : q (baseOrigin D x) y = (a.chart x).1
  germ : Function.uncurry transition =ᶠ[𝓝 (baseOrigin D x,q (baseOrigin D x) y)]
    fun p => betti (a.chart.symm (p.2,(chartAt S.model (D.projection x)).symm p.1))
  kodairaSpencer : ∀ μ, a.verticalFrame hx (verticalHiggs D x μ) =
    field (baseOrigin D x) μ (q (baseOrigin D x) y)

attribute [instance] LocalVariation.wn LocalVariation.wc LocalVariation.wr LocalVariation.wt
  LocalVariation.vn LocalVariation.vi LocalVariation.hn LocalVariation.hc
  LocalVariation.kn LocalVariation.kc LocalVariation.zn LocalVariation.zc

namespace LocalVariation

variable {D : HiggsMorphisms.Object S} {x : D.total.carrier} (m : LocalVariation D x)

def frame : NativeVertical D x ≃ₗ[ℝ] m.V :=
  reconstructionFrame m.a m.hx m.model.comparison

def flat : NativeLift D x :=
  realLift m.a m.hx (flatCoefficient m.transition (baseOrigin D x)
    (m.q (baseOrigin D x) m.y) m.model.comparison)

def complexA : NativeVertical D x →ₗ[ℝ] NativeVertical D x :=
  transportEnd m.frame m.model.A.toLinearMap

def complexB : NativeVertical D x →ₗ[ℝ] NativeVertical D x :=
  transportEnd m.frame m.model.B.toLinearMap

def metric (v w : NativeVertical D x) : ℝ := @inner ℝ m.V _ (m.frame v) (m.frame w)

def symplectic : NativeLift D x :=
  reconstructedSymplecticLift m.a m.hx m.model m.flat

theorem frame_higgs (μ : S.model) :
    m.frame (verticalHiggs D x μ) = m.model.higgsTangent μ :=
  congrArg m.model.comparison (m.kodairaSpencer μ)

theorem complexB_apply (v : NativeVertical D x) : m.complexB v = Complex.I • v :=
  transport_B m.a m.hx m.model v

theorem symplectic_formula :
    m.symplectic = Splittings.translate m.flat (-(2 * Real.sqrt 2) •
      ((HitchinTwist.inverse m.complexA m.complexB).comp (verticalHiggsLinear (D := D) (x := x)))) :=
  rfl

end LocalVariation

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
