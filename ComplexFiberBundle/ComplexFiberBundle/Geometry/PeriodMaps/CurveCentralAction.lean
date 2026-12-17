import ComplexFiberBundle.Geometry.PeriodMaps.CurveRepresent
import ComplexFiberBundle.Geometry.PeriodMaps.CurveIsomonodromy
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodCotangentField

/-!
We use d(exp(2πi ·)) at zero to identify the Lie algebra with ℂ. Thus the
Higgs coefficient of a zero-connection in logarithmic coordinates is
(2πi)⁻¹ times the output on the constant frame. The Čech convention
δh = hⱼ - hᵢ gives flat numerator t a - δh, with Hodge coordinate -u at
zero. Holding the flat coordinate fixed contributes the other minus sign.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.Rees
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ} [TopologicalSpace (Point S k)] {V : Variation S E I k}
    (m : Marking hf family V) {W : Opens S}
    (i : I) (s : W) (hs : s.val ∈ (V.ch i).base.source)

open TConnection ZeroHiggs ScalarHiggs
open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation

theorem zero_coefficient (L : Line hf W) (β : UnitForms hf L) (j : L.I)
    {x : X} (d : Projection D E f x) (y : X) :
    tau⁻¹ * lineOp hf 0 L β j d (fun _ => 1) y = (β j).coeff x d y := by
  simp [lineOp,tau_ne]

variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X]

def Marking.Central (z : HiggsSections hf family surj dim W) : Prop :=
  ∃ (U : Opens S) (hu : s.val ∈ U) (j : U ≤ W) (a : Logarithms hf U)
    (α : LocalForms hf a) (c : BasicCocycle hf U)
    (w : Omega D E f (preOpen hf.continuous U)),
    LineConnection hf 0 (expTransitions D a) α ∧ Nonempty (Resolves hf 0 a α c) ∧
    (∀ l : a.I, Omega.res (V := preOpen hf.continuous U ⊓ a.patch l)
      inf_le_left w = α l) ∧
    (∀ (l : a.I) (x : X) (d : Projection D E f x) (y : X),
      tau⁻¹ * lineOp hf 0 (expTransitions D a) α l d (fun _ => 1) y = (α l).coeff x d y) ∧
    ofCocycle hf family surj dim a w = restrictHiggs hf family surj dim j z ∧
    let r := (⟨s.val,hu⟩ : U)
    let F := periodsEquiv hf family surj dim U w
    let b := bOfCocycle hf family surj dim a
    (∀ᶠ y in 𝓝 s.val, m.rees i r hs surj dim a c y =
      (m.formCoord i r hs F y, m.lineCoord i r hs b y)) ∧
    ResidueAt V i ((V.ch i).base s.val) (m.rees i r hs surj dim a c s.val)

theorem Marking.central_action (z : HiggsSections hf family surj dim W) :
    m.Central i s hs surj dim z := by
  obtain ⟨U,hu,j,a,α,c,w,e,hc,hα,h⟩ := m.residual_section i s hs surj dim z
  unfold Marking.Central
  refine ⟨U,hu,j,a,α,c,w,(exp_operator_iff hf a α).mpr e,hc,hα,?_,h⟩
  intro l x d y
  exact zero_coefficient (hf := hf) (expTransitions D a) α l d y

/-- At a point of the analytic Dolbeault moduli space, the extension of
the horizontal lifts has the asserted residue in the intrinsic chart.
This is required of every continuous extension, with no condition on its
derivative at zero. -/
def Marking.Residual (p : SourceAtlas surj dim m s.val i hs)
    (z : HiggsSections hf family surj dim W) : Prop :=
  let point := (p.dol (higgsValue hf family surj dim z s)).val.value
  ∀ l : Sheet V, point ∈ (V.productAtlas.chart l).source →
    let w := V.productAtlas.chart l point
    let u := V.cotangentAtlas.chart l (V.cotangentEquiv point)
    ∀ (ξ : E) (Y : ℂ → Pair k), ContinuousAt Y 0 →
      (∀ t : ℂ, t ≠ 0 → Horizontal (V.ch l.id) (fun _ => (w.2,w.1.2)) w.1.1 ξ t (Y t)) →
      fderiv ℂ (fun r => V.cotangentAtlas.chart l
          (V.cotangentEquiv (V.productEquiv (V.sumOrbit ((V.sumAtlas.chart l.id).symm r)))))
        w (vertical E (Y 0)) = theta V l u ξ

theorem Marking.residual (p : SourceAtlas surj dim m s.val i hs)
    (z : HiggsSections hf family surj dim W) : m.Residual i s hs surj dim p z := by
  unfold Marking.Residual
  intro x l hl w u ξ Y hY h
  have he : u = V.localForward l w := V.forward_expr l x hl
  have hw : w ∈ (V.productAtlas.chart l).target := (V.productAtlas.chart l).map_source hl
  rw [he,theta_forward,← cotangentKS_apply V l hw ξ]
  exact (residual_comparison V l (z := fun _ => (w.2,w.1.2))
    (x := w.1.1) (differentiableAt_const _) hw ξ Y hY h).2

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
