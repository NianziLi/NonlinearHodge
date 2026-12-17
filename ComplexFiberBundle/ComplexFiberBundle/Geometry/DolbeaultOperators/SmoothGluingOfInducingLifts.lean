import ComplexFiberBundle.Geometry.DolbeaultOperators.LiftGluingCoordinates

noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
open Set Filter
open scoped Topology ContDiff Manifold BigOperators
open NonlinearHodge.PaperGeometry.ComplexConnections
namespace NzLean.ComplexGeometry
universe u v w
namespace AdaptedLifts

section Sums

lemma cut_sum {ι N : Type*} [AddCommMonoid N] (a : ι → ℝ) (s : Finset ι)
    (hs : ∀ i, a i ≠ 0 → i ∈ s) (g : ι → N)
    (hz : ∀ i, a i = 0 → g i = 0) :
    (∑ᶠ i, g i) = ∑ i ∈ s, g i := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact hs i (fun h => hi (hz i h))

variable {X : Type u} [TopologicalSpace X] {ι : Type w} {U : ι → Set X}
  (ρ : PartitionOfUnity ι X Set.univ)

lemma support_inside (hsub : ρ.IsSubordinate U) (i : ι) (x : X)
    (h : ρ i x ≠ 0) : x ∈ U i :=
  hsub i (subset_closure (show x ∈ Function.support (ρ i) from h))

/-- One finite set of indices suffices throughout a neighborhood. -/
lemma finite_near (x : X) :
    ∃ s : Finset ι, ∀ᶠ y in 𝓝 x, ∀ i, ρ i y ≠ 0 → i ∈ s := by
  classical
  have hlf : LocallyFinite (fun i => Function.support (ρ i)) := ρ.locallyFinite
  obtain ⟨V,hV,hfin⟩ := hlf x
  refine ⟨hfin.toFinset,?_⟩
  filter_upwards [hV] with y hy
  intro i hi
  have hm : y ∈ Function.support (ρ i) := hi
  apply hfin.mem_toFinset.mpr
  exact ⟨y,by constructor <;> assumption⟩

/-- Each weighted local function is smooth across the boundary of its
domain, since the weight vanishes on a neighborhood of every exterior
point. Local finiteness then reduces the sum to a smooth finite sum. -/
lemma smooth_weighted {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hsub : ρ.IsSubordinate U) (c : Y → X) (y : Y) (hc : ContinuousAt c y)
    (g : ι → Y → Z) (hr : ∀ i, ContDiffAt ℝ ∞ (fun z => ρ i (c z)) y)
    (hg : ∀ i, c y ∈ U i → ContDiffAt ℝ ∞ (g i) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ᶠ i, ρ i (c z) • g i z) y := by
  classical
  have hlim : Tendsto c (𝓝 y) (𝓝 (c y)) := hc
  let w : ι → Y → Z := fun i z => ρ i (c z) • g i z
  have hw (i : ι) : ContDiffAt ℝ ∞ (w i) y := by
    by_cases hi : c y ∈ U i
    · exact (hr i).smul (hg i hi)
    · have hclosed : IsClosed (closure (Function.support (ρ i))) := isClosed_closure
      have hout : c y ∉ closure (Function.support (ρ i)) := fun h => hi (hsub i h)
      have he : ∀ᶠ x in 𝓝 (c y), x ∉ closure (Function.support (ρ i)) :=
        hclosed.isOpen_compl.mem_nhds hout
      have hzero : w i =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [hlim.eventually he] with z hz
        have hz' : ρ i (c z) = 0 := by
          by_contra h
          exact hz (subset_closure (show c z ∈ Function.support (ρ i) from h))
        change ρ i (c z) • g i z = 0
        rw [hz',zero_smul]
      have hconst : ContDiffAt ℝ ∞ (fun _ : Y => (0 : Z)) y := contDiffAt_const
      exact hconst.congr_of_eventuallyEq hzero
  have hsmooth (s : Finset ι) : ContDiffAt ℝ ∞ (fun z => ∑ i ∈ s, w i z) y := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hw i).add ih
  obtain ⟨s,hs⟩ := finite_near ρ (c y)
  have heq : (fun z => ∑ᶠ i, ρ i (c z) • g i z) =ᶠ[𝓝 y]
      (fun z => ∑ i ∈ s, w i z) := by
    filter_upwards [hlim.eventually hs] with z hz
    exact cut_sum (fun i => ρ i (c z)) s hz (fun i => ρ i (c z) • g i z)
      (fun i hi => by simp only [hi,zero_smul])
  exact (hsmooth s).congr_of_eventuallyEq heq

variable {n m : ℕ}

/-- Values of the local maps outside their domains may be arbitrary.
Their weighted maps give the zero extensions by off_patch. -/
def paste (H : ι → X → Lift n m) : X → Lift n m :=
  fun x => ∑ᶠ i, (ρ i x : ℂ) • H i x

lemma off_patch (hsub : ρ.IsSubordinate U) (H : ι → X → Lift n m)
    (i : ι) (x : X) (hx : x ∉ U i) : (ρ i x : ℂ) • H i x = 0 := by
  have h : ρ i x = 0 := by
    by_contra hn
    exact hx (support_inside ρ hsub i x hn)
  simp only [h,Complex.ofReal_zero,zero_smul]

lemma paste_apply (H : ι → X → Lift n m) (x : X) (b : Conj (BVec n))
    (s : Finset ι) (hs : ∀ i, ρ i x ≠ 0 → i ∈ s) :
    paste ρ H x b = ∑ i ∈ s, (ρ i x : ℂ) • H i x b := by
  have h : paste ρ H x = ∑ i ∈ s, (ρ i x : ℂ) • H i x :=
    cut_sum (fun i => ρ i x) s hs (fun i => (ρ i x : ℂ) • H i x)
      (fun i hi => by simp only [hi,Complex.ofReal_zero,zero_smul])
  rw [h]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]

end Sums

namespace Atlas

variable {n m : ℕ} {X : Type u} {S : Type v}
  [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (TVec n m) X] [ChartedSpace (BVec n) S]
  [IsManifold 𝓘(ℝ,TVec n m) ∞ X] [IsManifold 𝓘(ℂ,BVec n) ∞ S]
  {f : X → S} (G : Atlas n m f)
  {ι : Type w} {U : ι → Set X}

lemma paste_frame (ρ : PartitionOfUnity ι X Set.univ) (H : ι → X → Lift n m)
    (j x : X) (b : BVec n) :
    G.framed j x (paste ρ H x) b = ∑ᶠ i, ρ i x • G.framed j x (H i x) b := by
  classical
  obtain ⟨s,hs⟩ := finite_near ρ x
  have hsx : ∀ i, ρ i x ≠ 0 → i ∈ s := hs.self_of_nhds
  let u := toConj (basePart (G.J j x x) b)
  have hcut := cut_sum (fun i => ρ i x) s hsx
    (fun i => ρ i x • G.framed j x (H i x) b)
    (fun i hi => by simp only [hi,zero_smul])
  change G.J x j x (readReal (paste ρ H x u)) = _
  rw [paste_apply ρ H x u s hsx,map_sum,map_sum,hcut]
  apply Finset.sum_congr rfl
  intro i _
  rw [readReal_weight,map_smul] <;> rfl

lemma paste_smooth (ρ : PartitionOfUnity ι X Set.univ)
    (hsub : ρ.IsSubordinate U)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,TVec n m) 𝓘(ℝ) ∞ (ρ i))
    (H : ι → X → Lift n m) (hH : ∀ i, G.SmoothOn (U i) (H i)) :
    G.SmoothOn Set.univ (paste ρ H) := by
  intro j x hx _ b
  let y := (G.t j x,b)
  let c : TVec n m × BVec n → X := fun z => (G.t j).symm z.1
  let g : ι → TVec n m × BVec n → TVec n m :=
    fun i z => G.framed j (c z) (H i (c z)) z.2
  have h₁ : ContDiffAt ℝ ∞ (fun z : TVec n m × BVec n => z.1) y :=
    contDiff_fst.contDiffAt
  have hcy : c y = x := (G.t j).left_inv hx
  have ht : Tendsto (fun z : TVec n m × BVec n => z.1) (𝓝 y) (𝓝 (G.t j x)) :=
    h₁.continuousAt
  have hc : ContinuousAt c y := by
    change Tendsto c (𝓝 y) (𝓝 (c y))
    rw [hcy]
    exact (inverse_tendsto (G.t j) hx).comp ht
  have hw (i : ι) : ContDiffAt ℝ ∞ (fun z => ρ i (c z)) y := by
    have h := smooth_in_chart (G.t j) (G.total_inv j) hx
      (g := fun p : X => ρ i p) (hr i x)
    have hcomp := coord_comp (fun z : TVec n m => ρ i ((G.t j).symm z))
      (fun z : TVec n m × BVec n => z.1) y h h₁
    exact hcomp
  have hg (i : ι) (hi : c y ∈ U i) : ContDiffAt ℝ ∞ (g i) y := by
    rw [hcy] at hi
    exact hH i j x hx hi b
  have h := smooth_weighted ρ hsub c y hc g hw hg
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun z => G.paste_frame ρ H j (c z) z.2

/-- Apply the partition identity in the actual quotient by the
conjugate vertical tangent. The quotient correspondence gives both
the projection equation and membership in the associated distribution. -/
lemma glue (d : X → QOp n m) (H : ι → X → Lift n m)
    (hH : ∀ i, G.RightOn d (U i) (H i))
    (ρ : PartitionOfUnity ι X Set.univ) (hsub : ρ.IsSubordinate U)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,TVec n m) 𝓘(ℝ) ∞ (ρ i)) :
    G.Inducing d (paste ρ H) := by
  classical
  refine ⟨G.paste_smooth ρ hsub hr H (fun i => (hH i).1),?_⟩
  intro x b
  obtain ⟨s,hs⟩ := finite_near ρ x
  have hsx : ∀ i, ρ i x ≠ 0 → i ∈ s := hs.self_of_nhds
  have hone : (∑ i ∈ s, ρ i x) = 1 :=
    (cut_sum (fun i => ρ i x) s hsx (fun i => ρ i x) (fun _ h => h)).symm.trans
      (ρ.sum_eq_one (Set.mem_univ x))
  have hc : (∑ i ∈ s, (ρ i x : ℂ)) = 1 := by
    have h := congrArg (algebraMap ℝ ℂ) hone
    rw [map_sum,map_one] at h
    exact h
  have hq : (Vbar n m).mkQ (paste ρ H x b) = (d x).val b := by
    rw [paste_apply ρ H x b s hsx,map_sum]
    calc
      _ = ∑ i ∈ s, (ρ i x : ℂ) • (d x).val b := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        by_cases hi : ρ i x = 0
        · simp only [hi,Complex.ofReal_zero,zero_smul]
        · have h := (right_iff (d x) (H i x)).mp
            ((hH i).2 x (support_inside ρ hsub i x hi))
          rw [h b]
      _ = (d x).val b := by rw [← Finset.sum_smul,hc,one_smul]
  have hv := class_spec (d x) (paste ρ H x b) b hq
  exact ⟨hv.1,hv.2,hq⟩

/-- The smooth partition theorem supplies a locally finite family of
supports on a Hausdorff σ-compact smooth manifold. -/
lemma exists_inducing [T2Space X] [SigmaCompactSpace X]
    (d : X → QOp n m) (hd : G.SmoothD d) :
    ∃ H : X → Lift n m, G.Inducing d H := by
  classical
  let O : X → Set X := fun i => (G.t i).source
  have ho : ∀ i, IsOpen (O i) := fun i => (G.t i).open_source
  have hcover : (Set.univ : Set X) ⊆ ⋃ i, O i :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,G.center x⟩
  obtain ⟨r,hs⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,TVec n m) (isClosed_univ : IsClosed (Set.univ : Set X)) O ho hcover
  have hr : ∀ i, ContMDiff 𝓘(ℝ,TVec n m) 𝓘(ℝ) ∞ (r.toPartitionOfUnity i) :=
    fun i => (r i).contMDiff
  refine ⟨paste r.toPartitionOfUnity (G.patch d),?_⟩
  exact G.glue (U := O) d (G.patch d) (G.patch_right d hd)
    r.toPartitionOfUnity hs hr

end Atlas

end AdaptedLifts

open AdaptedLifts

/-- Li–Sheng, §2, local construction and smooth gluing of inducing
connections in the existence step of Lemma 2.9. The coordinate
calculation identifies the complexified differential, its restriction
has the conjugate vertical kernel, and a smooth complex-linear right
inverse exists near every point. Every subordinate smooth partition
of unity gives the stated global inducing connection. The final clause
also gives existence on Hausdorff σ-compact manifolds without a supplied
partition. The lifting-condition equivalence of the parent lemma is a
separate assertion. -/
theorem smoothGluingOfInducingLifts
    {n m : ℕ} {X : Type u} {S : Type v}
    [TopologicalSpace X] [TopologicalSpace S]
    [ChartedSpace (TVec n m) X] [ChartedSpace (BVec n) S]
    [IsManifold 𝓘(ℝ,TVec n m) ∞ X] [IsManifold 𝓘(ℂ,BVec n) ∞ S]
    (f : X → S) (G : Atlas n m f) (D : X → QOp n m) (hD : G.SmoothD D) :
    (∀ x : X,
      G.df x = ContinuousLinearMap.fst ℝ (BVec n) (BVec m) ∧
      (∀ z : SplitComplexification (TVec n m),
        readReal (projection (pr n m) z) = G.df x (readReal z)) ∧
      Function.Surjective (restricted (D x)) ∧
      (LinearMap.ker (restricted (D x))).map (Ebar (D x)).subtype = Vbar n m ∧
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ∃ H : X → Lift n m, G.RightOn D O H) ∧
    (∀ (ι : Type w) (O : ι → Set X),
      (∀ i, IsOpen (O i)) → (∀ x : X, ∃ i, x ∈ O i) → LocallyFinite O →
      ∀ H : ι → X → Lift n m, (∀ i, G.RightOn D (O i) (H i)) →
      ∀ ρ : PartitionOfUnity ι X Set.univ, ρ.IsSubordinate O →
        (∀ i, ContMDiff 𝓘(ℝ,TVec n m) 𝓘(ℝ) ∞ (ρ i)) →
          G.Inducing D (paste ρ H)) ∧
    (T2Space X → SigmaCompactSpace X → ∃ H : X → Lift n m, G.Inducing D H) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact ⟨G.df_eq x,G.complexified_df x,restricted_surjective (D x),
      restricted_kernel (D x),(G.t x).source,(G.t x).open_source,G.center x,
      G.patch D x,G.patch_right D hD x⟩
  · intro ι O _ _ _ H hH ρ hsub hr
    exact G.glue D H hH ρ hsub hr
  · intro ht hσ
    let _ : T2Space X := ht
    let _ : SigmaCompactSpace X := hσ
    exact G.exists_inducing D hD

end NzLean.ComplexGeometry

end
