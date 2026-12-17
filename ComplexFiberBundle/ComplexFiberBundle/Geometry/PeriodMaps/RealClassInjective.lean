import ComplexFiberBundle.Geometry.PeriodMaps.HolomorphicSmoothSplit
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Tactic.Linarith
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


/-- Germs of locally constant real-valued functions. -/
def realCoeff (Y : Type) [TopologicalSpace Y] : Cech.Coeff Y ℝ :=
  fun x =>
    { carrier := {u | ∃ c : ℝ, ∀ᶠ y in 𝓝 x, u y = c}
      zero_mem' := ⟨0, Eventually.of_forall fun _ => rfl⟩
      add_mem' := by
        rintro u v ⟨a,ha⟩ ⟨b,hb⟩
        refine ⟨a+b,?_⟩
        filter_upwards [ha,hb] with y hy hz
        exact congrArg₂ (· + ·) hy hz
      neg_mem' := by
        rintro u ⟨a,ha⟩
        exact ⟨-a,ha.mono fun _ h => congrArg Neg.neg h⟩ }

variable (D Y : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [TopologicalSpace Y] [ChartedSpace D Y]

/-- Coefficient inclusion from the constant real sheaf. -/
theorem realToOx :
    MapsCoeff (realCoeff Y) (oxCoeff D Y) Complex.ofRealHom.toAddMonoidHom := by
  rintro x u ⟨c,hc⟩
  have he : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, u z = c := eventually_eventually_nhds.mpr hc
  refine he.mono fun y hy => ?_
  have hh : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (fun _ : Y => (c : ℂ)) y := contMDiffAt_const
  exact hh.congr_of_eventuallyEq (hy.mono fun _ h => congrArg Complex.ofReal h)

variable [IsManifold 𝓘(ℂ,D) ∞ Y]

/-- If the imaginary part has a local maximum, apply the maximum
modulus principle to the reciprocal of the complex difference from the point one unit vertically above the center. -/
private lemma local_imaginary_max {x : Y} {f : Y → ℂ}
    (hf : f ∈ oxCoeff D Y x) (hm : ∀ᶠ y in 𝓝 x, (f y).im ≤ (f x).im) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  let a : Y → ℂ := fun y => f x + Complex.I - f y
  have hx : a x = Complex.I := by simp [a]
  have hlo : ∀ᶠ y in 𝓝 x, 1 ≤ (a y).im := by
    filter_upwards [hm] with y hy
    simp only [a,Complex.sub_im,Complex.add_im,Complex.I_im]
    linarith
  have hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) a⁻¹ y := by
    have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ f y := hf
    filter_upwards [hs,hlo] with y hy hl
    have ha : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) a y :=
      (mdifferentiableAt_const (c := f x + Complex.I)).sub (hy.mdifferentiableAt (by simp))
    exact ha.inv (fun h => by simp [h] at hl; linarith)
  have hmax : IsLocalMax (norm ∘ a⁻¹) x := by
    filter_upwards [hlo] with y hy
    change ‖(a y)⁻¹‖ ≤ ‖(a x)⁻¹‖
    rw [norm_inv,norm_inv,hx,Complex.norm_I,inv_one]
    exact inv_le_one_of_one_le₀ (hy.trans (Complex.im_le_norm _))
  have h := Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hd hmax
  filter_upwards [hlo,h] with y hy hz
  change ‖(a y)⁻¹‖ = ‖(a x)⁻¹‖ at hz
  rw [norm_inv,norm_inv,hx,Complex.norm_I,inv_inj] at hz
  have hi : (a y).im = 1 := le_antisymm ((Complex.im_le_norm _).trans hz.le) hy
  have hs := Complex.sq_norm (a y)
  rw [hz,Complex.normSq_apply,hi] at hs
  have he : a y = Complex.I := by
    apply Complex.ext
    · rw [Complex.I_re]
      nlinarith
    · rwa [Complex.I_im]
  exact sub_right_injective (show f x + Complex.I - f y = f x + Complex.I - f x from he.trans hx.symm)

variable [CompactSpace Y]

/-- Propagate constancy of the common imaginary part along each connected
component. The representatives are only holomorphic near their own center. -/
private lemma local_const_of_common_im (F : Y → Y → ℂ) (hF : ∀ x, F x ∈ oxCoeff D Y x)
    (h : Y → ℝ) (he : ∀ x y, (F x y).im = h y) (x : Y) :
    ∀ᶠ y in 𝓝 x, F x y = F x x := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace D Y
  have hc : Continuous h := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hy : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (F y) z := hF y
    rw [show h = Complex.im ∘ F y from (funext (he y)).symm]
    exact Complex.continuous_im.continuousAt.comp hy.self_of_nhds.continuousAt
  let C := connectedComponent x
  have hop : IsOpen C := isOpen_connectedComponent
  have hclosed : IsClosed C := isClosed_connectedComponent
  obtain ⟨m,hm,hmax⟩ := hclosed.isCompact.exists_isMaxOn connectedComponent_nonempty
    hc.continuousOn
  have hconst (y : Y) (hy : y ∈ C) (heq : h y = h m) : ∀ᶠ z in 𝓝 y, F y z = F y y := by
    apply local_imaginary_max D Y (hF y)
    filter_upwards [hop.mem_nhds hy] with z hz
    rw [he,he,heq]
    exact hmax hz
  let A := C ∩ {y | h y = h m}
  have ha : IsClopen A := by
    refine ⟨hclosed.inter (isClosed_eq hc continuous_const),isOpen_iff_mem_nhds.mpr ?_⟩
    rintro y ⟨hy,hym⟩
    filter_upwards [hop.mem_nhds hy,hconst y hy hym] with z hz hez
    refine ⟨hz,?_⟩
    change h z = h m
    rw [← he y z, hez, he, hym]
  have hx : x ∈ A := ha.connectedComponent_subset (show m ∈ A from ⟨hm,rfl⟩)
    (by rw [← connectedComponent_eq hm]; exact mem_connectedComponent)
  exact hconst x hx.1 hx.2

/-- The direct image coefficient morphism is injective on real
first cohomology. No connectedness assumption on Y is needed. -/
theorem realToOx_injective : Function.Injective ((realToOx D Y).mapHOne ⊤) := by
  intro p q
  refine Quot.inductionOn p ?_
  intro r
  refine Quot.inductionOn q ?_
  intro s
  let i := realToOx D Y
  change clQ (i.mapCode r) = clQ (i.mapCode s) → clQ r = clQ s
  rw [eq_classes,eq_classes]
  rintro ⟨g,hg⟩
  let F := fun x => (i.mapCode s).rep x - (i.mapCode r).rep x - g
  have hF (x : Y) : F x ∈ oxCoeff D Y x := hg x (mem_univ x)
  have he (x y : Y) :
      F x y = (s.rep x y : ℂ) - (r.rep x y : ℂ) - g y := rfl
  have him (x y : Y) : (F x y).im = -(g y).im := by simp [he]
  refine ⟨fun z => (g z).re,?_⟩
  intro x _
  refine ⟨(F x x).re,?_⟩
  filter_upwards [local_const_of_common_im D Y F hF (fun z => -(g z).im) him x] with y hy
  change s.rep x y - r.rep x y - (g y).re = (F x x).re
  rw [← hy,he,Complex.sub_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
