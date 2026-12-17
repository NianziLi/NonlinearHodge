import ComplexFiberBundle.Geometry.FlatBundles.FlatHorizontalAtlas
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinHolonomyGroupoid

/-! # Global transport of a flat atlas with group-valued transitions -/

noncomputable section

open CategoryTheory Set Topology Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

universe u
variable {ι B G : Type u} [TopologicalSpace B] [Group G]

/-- A cover together with a choice of one reference chart at each point. -/
structure TransportCover (ι B : Type u) [TopologicalSpace B] where
  domain : ι → Set B
  isOpen_domain : ∀ i, IsOpen (domain i)
  indexAt : B → ι
  mem_domain : ∀ x, x ∈ domain (indexAt x)

/-- Flat transition functions act by left multiplication on the fiber. -/
structure FlatTransportAtlas (cover : TransportCover ι B) (G : Type u) [Group G] where
  transition : ι → ι → B → G
  transition_self : ∀ i x, x ∈ cover.domain i → transition i i x = 1
  transition_comp : ∀ i j k x, x ∈ cover.domain i ∩ cover.domain j ∩ cover.domain k →
    transition j k x * transition i j x = transition i k x
  locallyConstant : ∀ i j, IsLocallyConstant (fun x : ↥(cover.domain i ∩ cover.domain j) =>
    transition i j x.val)

namespace FlatTransportAtlas

variable {cover : TransportCover ι B} (atlas : FlatTransportAtlas cover G)

open FlatCharts Suspension

/-- The same fibers with the discrete topology for horizontal path lifting. -/
def horizontalCore : FiberBundleCore ι B (Plaque G) where
  baseSet := cover.domain
  isOpen_baseSet := cover.isOpen_domain
  indexAt := cover.indexAt
  mem_baseSet_at := cover.mem_domain
  coordChange i j x value := ⟨atlas.transition i j x * value.point⟩
  coordChange_self i x hx value := by cases value; simp [atlas.transition_self i x hx]
  coordChange_comp i j k x hx value := by
    simpa only [mul_assoc] using congrArg (fun g : G => Plaque.mk (g * value.point))
      (atlas.transition_comp i j k x hx)
  continuousOn_coordChange i j := by
    rw [continuousOn_iff_continuous_restrict]
    apply IsLocallyConstant.continuous
    let W := (cover.domain i ∩ cover.domain j) ×ˢ (univ : Set (Plaque G))
    let base (v : W) : ↥(cover.domain i ∩ cover.domain j) := ⟨v.val.1,v.property.1⟩
    have hb : Continuous base := (continuous_subtype_val.fst).subtype_mk _
    have hp : IsLocallyConstant (fun v : W => v.val.2) :=
      (IsLocallyConstant.iff_continuous _).mpr continuous_subtype_val.snd
    exact (((atlas.locallyConstant i j).comp_continuous hb).prodMk hp).comp
      (fun p => Plaque.mk (p.1 * p.2.point))

theorem isCoveringMap : IsCoveringMap atlas.horizontalCore.proj := by
  intro b
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Plaque G)
  exact IsEvenlyCovered.of_trivialization (t := atlas.horizontalCore.localTrivAt b)
    (cover.mem_domain b)

private def fiberFrame (x : B) : G ≃ CoverFiber atlas.horizontalCore.proj x where
  toFun g := ⟨⟨x,⟨g⟩⟩,rfl⟩
  invFun q := q.val.2.point
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨x,⟨g⟩⟩,rfl⟩; rfl

private def liftedPath {x y : B} (γ : Path x y) (g : G) :=
  coverLift atlas.isCoveringMap γ (atlas.fiberFrame x g)

private def value {x y : B} (γ : Path x y) (g : G) (v : unitInterval) : G :=
  (atlas.liftedPath γ g v).2.point

@[simp] private theorem value_zero {x y : B} (γ : Path x y) (g : G) :
    atlas.value γ g 0 = g :=
  congrArg (fun q : atlas.horizontalCore.TotalSpace => q.2.point) (atlas.liftedPath γ g).source

/-- A path segment contained in a single chart has constant parallel
label in that chart. The formula uses the reference chart at each end. -/
private theorem value_segment {x y : B} (γ : Path x y) (g : G) (i : ι)
    {v w : unitInterval} (h : v ≤ w) (patch : Icc v w ⊆ γ ⁻¹' cover.domain i) :
    atlas.value γ g w =
      atlas.transition i (cover.indexAt (γ w)) (γ w) *
        (atlas.transition (cover.indexAt (γ v)) i (γ v) * atlas.value γ g v) := by
  let lift := atlas.liftedPath γ g
  let e := atlas.horizontalCore.localTriv i
  let label (t : unitInterval) := (e (lift t)).2
  have over (t : unitInterval) : (lift t).1 = γ t :=
    projects_coverLift atlas.isCoveringMap γ (atlas.fiberFrame x g) t
  have cont : ContinuousOn label (Icc v w) := by
    apply (e.continuousOn_toFun.comp lift.continuous.continuousOn ?_).snd
    intro t ht
    apply e.mem_source.2
    change (lift t).1 ∈ cover.domain i
    rw [over]
    exact patch ht
  have conn : IsPreconnected (Icc v w) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Set.image_subtype_val_Icc]
    exact isPreconnected_Icc
  have same : label v = label w := (conn.image label cont).subsingleton
    ⟨v,⟨le_rfl,h⟩,rfl⟩ ⟨w,⟨h,le_rfl⟩,rfl⟩
  have eq := congrArg Plaque.point same
  change atlas.transition (cover.indexAt (lift v).1) i (lift v).1 * atlas.value γ g v =
    atlas.transition (cover.indexAt (lift w).1) i (lift w).1 * atlas.value γ g w at eq
  rw [over, over] at eq
  rw [eq, ← mul_assoc, atlas.transition_comp, atlas.transition_self, one_mul]
  · exact cover.mem_domain _
  · exact ⟨⟨cover.mem_domain _, patch ⟨h,le_rfl⟩⟩,cover.mem_domain _⟩

private theorem value_right {x y : B} (γ : Path x y) (g : G) :
    atlas.value γ g 1 = atlas.value γ 1 1 * g := by
  obtain ⟨v, hv0, mono, ⟨N,hN⟩, each⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (cover.isOpen_domain i).preimage γ.continuous)
      (fun t _ => Set.mem_iUnion.2 ⟨cover.indexAt (γ t),cover.mem_domain _⟩)
  have step (n : ℕ) : atlas.value γ g (v n) = atlas.value γ 1 (v n) * g := by
    induction n with
    | zero => rw [hv0, value_zero, value_zero, one_mul]
    | succ n ih =>
      obtain ⟨i,patch⟩ := each n
      rw [atlas.value_segment γ g i (mono n.le_succ) patch,
        atlas.value_segment γ 1 i (mono n.le_succ) patch, ih]
      simp only [mul_assoc]
  simpa only [hN N le_rfl] using step N

private def transportValue {x y : FundamentalGroupoid B} (f : x ⟶ y) (g : G) : G :=
  (atlas.fiberFrame y.as).symm
    ((horizontalFunctor atlas.isCoveringMap).map f (atlas.fiberFrame x.as g))

private theorem transportValue_right {x y : FundamentalGroupoid B} (f : x ⟶ y) (g : G) :
    atlas.transportValue f g = atlas.transportValue f 1 * g := by
  induction f using Quotient.inductionOn with
  | h γ => exact atlas.value_right γ g

/-- Global parallel transport obtained by lifting paths to the
covering associated to the flat transition functions. -/
def transport {x y : FundamentalGroupoid B} (f : x ⟶ y) : G :=
  atlas.transportValue f 1

@[simp] theorem transport_id (x : FundamentalGroupoid B) :
    atlas.transport (𝟙 x) = 1 := by
  unfold transport transportValue
  have id_eq := (horizontalFunctor atlas.isCoveringMap).map_id x
  rw [id_eq]
  exact (atlas.fiberFrame x.as).symm_apply_apply 1

theorem transport_comp {x y z : FundamentalGroupoid B} (f : x ⟶ y) (g : y ⟶ z) :
    atlas.transport (f ≫ g) = atlas.transport g * atlas.transport f := by
  have comp : atlas.transport (f ≫ g) = atlas.transportValue g (atlas.transport f) := by
    unfold transport transportValue
    rw [Functor.map_comp]
    erw [(atlas.fiberFrame y.as).apply_symm_apply]
    rfl
  rw [comp, atlas.transportValue_right]
  rfl

/-- For a path contained in one chart, transport is the product of
the two changes between that chart and the chosen endpoint charts. -/
theorem transport_path_of_range_subset {x y : B} (γ : Path x y) (i : ι)
    (patch : ∀ t, γ t ∈ cover.domain i) :
    atlas.transport (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y from ⟦γ⟧) =
      atlas.transition i (cover.indexAt y) y * atlas.transition (cover.indexAt x) i x := by
  change atlas.value γ 1 1 = _
  simpa only [value_zero, Path.source, Path.target, mul_one] using
    atlas.value_segment γ 1 i (show (0 : unitInterval) ≤ 1 from zero_le_one) (fun t _ => patch t)

/-- If the chart changes lie in a subgroup, so does the global transport.
The finite subdivision avoids any global trivialization hypothesis. -/
theorem transport_mem_subgroup (H : Subgroup G)
    (mem : ∀ i j x, x ∈ cover.domain i → x ∈ cover.domain j → atlas.transition i j x ∈ H)
    {x y : FundamentalGroupoid B} (f : x ⟶ y) : atlas.transport f ∈ H := by
  induction f using Quotient.inductionOn with
  | h γ =>
    obtain ⟨v,hv0,mono,⟨N,hN⟩,each⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval
        (fun i => (cover.isOpen_domain i).preimage γ.continuous)
        (fun t _ => Set.mem_iUnion.2 ⟨cover.indexAt (γ t),cover.mem_domain _⟩)
    have step (n : ℕ) : atlas.value γ 1 (v n) ∈ H := by
      induction n with
      | zero => rw [hv0, value_zero]; exact H.one_mem
      | succ n ih =>
        obtain ⟨i,patch⟩ := each n
        have le := mono n.le_succ
        rw [atlas.value_segment γ 1 i le patch]
        exact H.mul_mem (mem _ _ _ (patch ⟨le,le_rfl⟩) (cover.mem_domain _))
          (H.mul_mem (mem _ _ _ (cover.mem_domain _) (patch ⟨le_rfl,le⟩)) ih)
    simpa only [hN N le_rfl] using! step N

section Variation

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A]
  (family : ℝ → FlatTransportAtlas cover Aˣ)
  (dTransition : ∀ i j x, x ∈ cover.domain i → x ∈ cover.domain j →
    ∃ d : A, HasDerivAt (fun s => ((family s).transition i j x : A)) d 0)

include dTransition in
/-- A fixed finite subdivision of each path works for the entire
family. Differentiating its finite product gives the derivative of the
global transport on every arrow of the fundamental groupoid. -/
theorem exists_hasDerivAt_transport {x y : FundamentalGroupoid B} (f : x ⟶ y) :
    ∃ d : A, HasDerivAt (fun s => ((family s).transport f : A)) d 0 := by
  induction f using Quotient.inductionOn with
  | h γ =>
    obtain ⟨v,hv0,mono,⟨N,hN⟩,each⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval
        (fun i => (cover.isOpen_domain i).preimage γ.continuous)
        (fun t _ => Set.mem_iUnion.2 ⟨cover.indexAt (γ t),cover.mem_domain _⟩)
    have step (n : ℕ) : ∃ d : A, HasDerivAt (fun s => ((family s).value γ 1 (v n) : A)) d 0 := by
      induction n with
      | zero =>
        refine ⟨0, (hasDerivAt_const (0 : ℝ) (1 : A)).congr_of_eventuallyEq ?_⟩
        exact Eventually.of_forall fun s => by simp only [hv0, value_zero, Units.val_one]
      | succ n ih =>
        obtain ⟨d,hd⟩ := ih
        obtain ⟨i,patch⟩ := each n
        have le := mono n.le_succ
        obtain ⟨_, left⟩ := dTransition (cover.indexAt (γ (v n))) i (γ (v n))
          (cover.mem_domain _) (patch ⟨le_rfl,le⟩)
        obtain ⟨_, right⟩ := dTransition i (cover.indexAt (γ (v (n+1)))) (γ (v (n+1)))
          (patch ⟨le,le_rfl⟩) (cover.mem_domain _)
        refine ⟨_, (right.mul (left.mul hd)).congr_of_eventuallyEq ?_⟩
        exact Eventually.of_forall fun s =>
          congrArg Units.val ((family s).value_segment γ 1 i le patch)
    simpa only [hN N le_rfl] using! step N

include dTransition in
/-- The derivative of the global family gives a transport variation
with multiplication induced by actual path composition. -/
def transportVariation : TransportVariation (FundamentalGroupoid B) A :=
  TransportVariation.ofFamily
    (fun {x y} (f : x ⟶ y) s => (family s).transport f)
    (fun x s => (family s).transport_id x)
    (fun f g s => (family s).transport_comp f g)
    (fun f => (exists_hasDerivAt_transport family dTransition f).choose)
    (fun f => (exists_hasDerivAt_transport family dTransition f).choose_spec)

end Variation

end FlatTransportAtlas

end NonlinearHodge.PaperGeometry.RelativeHolonomy
