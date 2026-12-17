import ComplexFiberBundle.Geometry.AtiyahClass.BaseCurvatureObstruction
import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedPresentation

/-! # Gluing product horizontal lifts over entire inverse images of base opens -/

noncomputable section
open CategoryTheory TopologicalSpace
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι κ : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

/-- An adapted refinement of bundle product charts. Within one product
chart a change of fiber coordinates has zero vertical derivative along the
horizontal coordinate direction. -/
structure BaseProductCover where
  opens : κ → Opens S
  covers : ∀ s : S, ∃ j, s ∈ opens j
  charts : κ → Set ι
  coversFiber : ∀ j x, f x ∈ opens j → ∃ i ∈ charts j, x ∈ U.U i
  transition : ∀ j i a, i ∈ charts j → a ∈ charts j → ∀ x (_hx : f x ∈ opens j)
    (hi : x ∈ U.U i) (ha : x ∈ U.U a) (b : B),
    (k.totalD a ⟨x, ha⟩ ((k.totalD i ⟨x, hi⟩).symm (b, 0))).2 = 0

open Filter
open scoped Topology

omit [FiniteDimensional ℂ B] in
/-- Within a bundle trivialization the two fiber charts are related by a
function of the fiber coordinate alone. Differentiating this germ proves
the horizontal transition condition in `BaseProductCover`. -/
theorem horizontal_transition_of_product_germ (i a : ι) (x : X)
    (hi : x ∈ U.U i) (ha : x ∈ U.U a)
    (ψ : V → V) (hψ : DifferentiableAt ℂ ψ (k.chart i x).2)
    (germ : Prod.snd ∘ k.chart a =ᶠ[𝓝 x] ψ ∘ (Prod.snd ∘ k.chart i)) (b : B) :
    (k.totalD a ⟨x, ha⟩ ((k.totalD i ⟨x, hi⟩).symm (b, 0))).2 = 0 := by
  have left := (hasMFDerivAt_snd (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,V)) (k.chart a x)).comp
    x (k.total_derivative a ⟨x, ha⟩)
  have inner := (hasMFDerivAt_snd (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,V)) (k.chart i x)).comp
    x (k.total_derivative i ⟨x, hi⟩)
  have right := hψ.hasFDerivAt.hasMFDerivAt.comp x inner
  have eq := germ.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,V))
  rw [left.mfderiv, right.mfderiv] at eq
  have h := congrArg (fun L : E →L[ℂ] V => L ((k.totalD i ⟨x, hi⟩).symm (b, 0))) eq
  change (k.totalD a ⟨x,ha⟩ _).2 =
    (fderiv ℂ ψ (k.chart i x).2) ((k.totalD i ⟨x,hi⟩ ((k.totalD i ⟨x,hi⟩).symm (b,0))).2) at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using h

variable {k} (P : BaseProductCover (κ := κ) k)

omit [FiniteDimensional ℂ B] in
theorem BaseProductCover.standard_agree {j i a} (hi : i ∈ P.charts j) (ha : a ∈ P.charts j)
    (x : X) (hx : f x ∈ P.opens j) (xi : x ∈ U.U i) (xa : x ∈ U.U a) :
    k.standardSplitting i ⟨x,xi⟩ = k.standardSplitting a ⟨x,xa⟩ := by
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  apply (k.totalD a ⟨x, xa⟩).injective
  erw [k.standard_coordinates a ⟨x,xa⟩ b]
  apply Prod.ext
  · erw [k.base_block, (k.standardSplitting i ⟨x,xi⟩).property]
  · have hi' := k.standard_coordinates i ⟨x,xi⟩ b
    have eq := congrArg (k.totalD i ⟨x,xi⟩).symm hi'
    erw [ContinuousLinearEquiv.symm_apply_apply] at eq
    erw [eq]
    exact P.transition j i a hi ha x hx xi xa _

variable (F : TopCat.of X ⟶ TopCat.of S) (hF : ⇑F = f)
variable (tr : HolomorphicFrames.HolomorphicTransitions (E := E)
  (HolomorphicFrames.homFrames k.baseFrame k.totalFrame))

/-- The compatible standard horizontal lifts glue over each base open and
give exactly the input used by the obstruction on the base. -/
def BaseProductCover.saturatedSplittings :
    BaseObstruction.SaturatedSplittings F k.holomorphicSequence κ := by
  classical
  let pick (j : κ) (x : (Opens.map F).obj (P.opens j)) :=
    P.coversFiber j x.val (hF ▸ x.property)
  let lift (j : κ) (x : (Opens.map F).obj (P.opens j)) :=
    k.standardSplitting (pick j x).choose ⟨x.val, (pick j x).choose_spec.2⟩
  refine ⟨P.opens, P.covers, fun j => ⟨fun x => (lift j x).val, ?_⟩,
    fun j x => LinearMap.ext (lift j x).property⟩
  change k.holomorphicSequence.ambient.pred (U := (Opens.map F).obj (P.opens j)) (fun x => (lift j x).val)
  apply k.holomorphicSequence.ambient.locality
  intro x
  let i := (pick j x).choose
  let W := (Opens.map F).obj (P.opens j) ⊓ U.U i
  let a : W ⟶ (Opens.map F).obj (P.opens j) := homOfLE inf_le_left
  let b : W ⟶ U.U i := homOfLE inf_le_right
  refine ⟨W, ⟨x.property, (pick j x).choose_spec.2⟩, a, ?_⟩
  let a₀ := fun z : U.U i => (k.standardSplitting i z).val
  have ha₀ : k.holomorphicSequence.ambient.pred a₀ := (k.regularPrecomposition.ambient a₀).1 (k.standardRegular tr i)
  have hl := k.holomorphicSequence.ambient.res b a₀ ha₀
  have eq : (fun y : W => (lift j ⟨y.val, y.property.1⟩).val) =
      (fun y : W => (k.standardSplitting i ⟨y.val, y.property.2⟩).val) := by
    funext y
    exact congrArg Subtype.val (P.standard_agree (pick j ⟨y.val, y.property.1⟩).choose_spec.1
      (pick j x).choose_spec.1 y.val (hF ▸ y.property.1) _ y.property.2)
  exact eq.symm ▸ hl

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
