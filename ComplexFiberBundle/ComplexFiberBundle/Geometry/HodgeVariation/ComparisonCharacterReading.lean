import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonRepresentatives

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative


variable {A genus L} (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)




variable {Y : ∀ s, bundleLabels A genus L s ss → Type l}
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (RadialCoordinates.fiberCharts (c s) b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (h : ∀ s, (R s).center ss (c s) ≃ FiberSpace L (curveCoordinates A) s)
    (adjoint : Coord (LieCharts.ofComplex e L).dim → Coord (LieCharts.ofComplex e L).dim) (K : Subgroup G)


omit [T2Space G] [ConnectedSpace G] in
/-- The marked character at the center has been transported by the
actual marking. Its pullback fixes every de Rham class at the center. -/
theorem central_pull (s : S) (y : FiberSpace L (curveCoordinates A) s) :
    flatValue y = pullClass (LieCharts.ofComplex e L)
      ((R s).α ⟨s,(R s).N.mem⟩).symm (flatValue y) := by
  apply ((R s).formula ⟨s,(R s).N.mem⟩ y y).mp
  exact congrArg Prod.snd ((flatProduct (R s).N L).normal y)

variable (hc : OnEachCurve ss R c h adjoint K)
    (hv : CharacterValues ss R c χ adjoint K)

include hc hv in
theorem normalized_reading (s : S) (δ : bundleLabels A genus L s ss)
    (b : (R s).Base)
    (x : Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (RadialCoordinates.fiberCharts (c s) b)
      (hodgeGroup L) 1) :
    reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L) x.val.val
      (flatValue ((R s).normalized ss (c s) (χ s) (h s) b ⟨δ,x⟩)) := by
  let u : ↥(R s).N.domain := ⟨s,(R s).N.mem⟩
  let b₀ := (R s).φ u
  let m := ((R s).α u).symm
  let C := RadialCoordinates.fiberCharts (c s)
  let f₀ := Marked.fiberMap (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (C b₀) (hodgeGroup L) 1 m
  let x₀ := (χ s δ b₀).symm (χ s δ b x)
  let a := f₀.symm x₀
  let v := (centerFiber ss R c s).symm ⟨δ,a⟩
  let y := h s v
  have hr := (hc s v y).mp rfl
  dsimp only [v] at hr
  rw [Equiv.apply_symm_apply] at hr
  have hr₀ : reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L) a.val.val
      (pullClass (LieCharts.ofComplex e L) m (flatValue y)) := by
    rw [← show flatValue y = pullClass (LieCharts.ofComplex e L) m (flatValue y)
      from central_pull R s y]
    exact hr
  have hx₀ : reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L) (f₀ a).val.val (flatValue y) :=
    (read_marked_fiber (H := hodgeGroup L) (k := 1) m a (flatValue y)).mp hr₀
  have ha : f₀ a = x₀ := f₀.apply_symm_apply _
  rw [ha] at hx₀
  exact (hv s δ b x b₀ x₀ ((χ s δ b₀).apply_symm_apply _).symm (flatValue y)).mpr hx₀

include hc hv in
theorem actual_reading (s : S) (z : (R s).dolbeault ss (c s)) :
    reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L) z.2.2.val.val
      (flatValue ((R s).onCurve ss (c s) (χ s) (h s) z.2.1 ⟨z,rfl⟩)) := by
  let y := (R s).onCurve ss (c s) (χ s) (h s) z.2.1 ⟨z,rfl⟩
  have eq := ((R s).comparison_iff ss (c s) (χ s) (h s) z y).mp rfl
  change reads (H := hodgeGroup L) (k := (1:G)) adjoint K (LieCharts.ofComplex e L) z.2.2.val.val (flatValue y)
  rw [eq]
  let m := ((R s).α z.2.1).symm
  let f₀ := Marked.fiberMap (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep z.1).A
    (RadialCoordinates.fiberCharts (c s) ((R s).φ z.2.1)) (hodgeGroup L) 1 m
  exact (read_marked_fiber (H := hodgeGroup L) (k := 1) m z.2.2 _).mpr
    (normalized_reading ss R c χ h adjoint K hc hv s z.1 _ (f₀ z.2.2))


end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
