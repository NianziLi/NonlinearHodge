import NonlinearBKNMorphism.Examples.Subfibrations.EulerPlane
import NonlinearBKNMorphism.Examples.Subfibrations.EulerGlue

/-!
A finite atlas with compact cores determines a class of small open sets.
The Euler characteristic is evaluated by the nerve of any cover in this
class. In particular the count is fixed before choosing a map of curves.
-/

noncomputable section
open Set Filter Topology
open scoped Classical

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {X : Type*} [TopologicalSpace X]

private theorem complex_test {ι : Type*} [Finite ι] (s : ι → Set ℂ)
    (ho : ∀ i, IsOpen (s i)) (hc : ∀ i, Convex ℝ (s i))
    {K : Set ℂ} (hk : IsCompact K) (hs : ∀ i, s i ⊆ K) :
    ∃ L : Test ℂ, ∀ i, L (mark (s i)) = weight (s i) := by
  let e := Complex.equivRealProdCLM
  obtain ⟨P,hP⟩ := plane (fun i => e '' s i)
    (fun i => ⟨e.isOpenMap _ (ho i), (hc i).linear_image e.toLinearEquiv.toLinearMap,
      e '' K, hk.image e.continuous, image_mono (hs i)⟩)
  let L : (ℂ → ℤ) →ₗ[ℤ] (ℝ × ℝ → ℤ) :=
    { toFun := fun f x => f (e.symm x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨P.comp L, fun i => ?_⟩
  have he : L (mark (s i)) = mark (e '' s i) := by
    ext x
    change mark _ (e.symm x) = _
    simp [mark, e.image_eq_preimage_symm]
  rw [LinearMap.comp_apply, he, hP]
  simp [weight]

private theorem chart_test {ι : Type*} [Finite ι] (c : OpenPartialHomeomorph X ℂ)
    (s : ι → Set X) (ho : ∀ i, IsOpen (s i)) (hc : ∀ i, Convex ℝ (c '' s i))
    {K : Set X} (hk : IsCompact K) (hd : K ⊆ c.source) (hs : ∀ i, s i ⊆ K) :
    ∃ L : Test X, ∀ i, L (mark (s i)) = weight (s i) := by
  obtain ⟨P,hP⟩ := complex_test (fun i => c '' s i)
    (fun i => c.isOpen_image_of_subset_source (ho i) ((hs i).trans hd)) hc
    (hk.image_of_continuousOn (c.continuousOn.mono hd)) (fun i => image_mono (hs i))
  let L : (X → ℤ) →ₗ[ℤ] (ℂ → ℤ) :=
    { toFun := fun f z => if z ∈ c.target then f (c.symm z) else 0
      map_add' := by intros; ext z; by_cases hz : z ∈ c.target <;> simp [hz]
      map_smul' := by intros; ext z; by_cases hz : z ∈ c.target <;> simp [hz] }
  refine ⟨P.comp L, fun i => ?_⟩
  have he : L (mark (s i)) = mark (c '' s i) := by
    ext z
    change (if z ∈ c.target then mark _ (c.symm z) else 0) = _
    rw [c.image_eq_target_inter_inv_preimage ((hs i).trans hd)]
    by_cases hz : z ∈ c.target <;> simp [mark,hz]
  rw [LinearMap.comp_apply, he, hP]
  simp [weight]

/-- Each compact core lies within one complex coordinate chart. -/
structure CoreAtlas (X : Type*) [TopologicalSpace X] where
  n : ℕ
  c : Fin n → OpenPartialHomeomorph X ℂ
  K : Fin n → Set X
  compact : ∀ i, IsCompact (K i)
  inside : ∀ i, K i ⊆ (c i).source
  covers : ∀ x, ∃ i, x ∈ interior (K i)

namespace CoreAtlas

variable (A : CoreAtlas X)

/-- Whenever a set meets the core of a chart, it has a convex image in
that chart. Containment in one core also supplies a bound on its image. -/
structure Good (U : Set X) : Prop where
  isOpen : IsOpen U
  small : ∃ i, U ⊆ A.K i
  compatible : ∀ i, (U ∩ A.K i).Nonempty →
    U ⊆ (A.c i).source ∧ Convex ℝ (A.c i '' U)

theorem Good.inter {A : CoreAtlas X} {U V : Set X} (hu : A.Good U) (hv : A.Good V) :
    A.Good (U ∩ V) := by
  obtain ⟨j,hj⟩ := hu.small
  refine ⟨hu.isOpen.inter hv.isOpen, ⟨j, inter_subset_left.trans hj⟩, ?_⟩
  rintro i ⟨x,⟨hx,hy⟩,hk⟩
  obtain ⟨h₁,h₂⟩ := hu.compatible i ⟨x,hx,hk⟩
  obtain ⟨h₃,h₄⟩ := hv.compatible i ⟨x,hy,hk⟩
  refine ⟨inter_subset_left.trans h₁, ?_⟩
  rw [(A.c i).injOn.image_inter h₁ h₃]
  exact h₂.inter h₄

theorem Good.connected {A : CoreAtlas X} {U : Set X} (hu : A.Good U) :
    IsPreconnected U := by
  obtain ⟨i, hi⟩ := hu.small
  by_cases h : U.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hd, hc⟩ := hu.compatible i ⟨x,hx,hi hx⟩
    have eq : (A.c i).symm '' (A.c i '' U) = U := by
      rw [Set.image_image]
      exact image_congr (fun _ hy => (A.c i).left_inv (hd hy)) |>.trans (image_id _)
    rw [← eq]
    exact hc.isPreconnected.image _ ((A.c i).continuousOn_symm.mono
      (image_subset_iff.mpr (hd.trans (A.c i).source_preimage_target)))
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

def rule : LocalRule X where
  good := A.Good
  inter := Good.inter
  localTest := by
    intro U hu F hF
    obtain ⟨i,hi⟩ := (show A.Good U from hu).small
    have hc (V : F) : Convex ℝ (A.c i '' (U ∩ V.val)) := by
      by_cases h : (U ∩ V.val).Nonempty
      · obtain ⟨x,hx⟩ := h
        exact ((hu.inter (hF V.val V.property)).compatible i ⟨x,hx,hi hx.1⟩).2
      · rw [not_nonempty_iff_eq_empty.mp h, image_empty]
        exact convex_empty
    obtain ⟨L,hL⟩ := chart_test (A.c i) (fun V : F => U ∩ V.val)
      (fun V => hu.isOpen.inter (hF V.val V.property).isOpen) hc (A.compact i) (A.inside i)
      (fun _ => inter_subset_left.trans hi)
    exact ⟨L, fun V hv => hL ⟨V,hv⟩⟩

theorem equal {F G : Finset (Set X)} (hF : ∀ U ∈ F, A.Good U)
    (hG : ∀ U ∈ G, A.Good U) (he : total F = total G) : nerve F = nerve G :=
  A.rule.equal hF hG he

end CoreAtlas
end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
