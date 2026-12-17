import ComplexFiberBundle.Geometry.HodgeVariation.LinearDiskPerturbations
import ComplexFiberBundle.Geometry.HodgeVariation.LocalizedTangentDirections
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000


namespace DiskMotion
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]


section Uniformity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem local_regular {f : E → E} {x : E} (h : ContDiffAt ℝ ∞ f x)
    (hu : IsUnit (fderiv ℝ f x)) : ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ f = e := by
  obtain ⟨a,ha⟩ := hu
  let L := ContinuousLinearEquiv.unitsEquiv ℝ E a
  have hh : HasFDerivAt f (L : E →L[ℝ] E) x := by
    have he : (L : E →L[ℝ] E) = fderiv ℝ f x := ha
    rw [he]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  have hs := h.hasStrictFDerivAt hh (by simp)
  exact ⟨hs.toOpenPartialHomeomorph f,hs.mem_toOpenPartialHomeomorph_source,rfl⟩

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem open_injective {s : Set E} {f : E → E} (ho : IsOpen s)
    (hi : InjOn f s) (hl : IsLocalHomeomorphOn f s) :
    ∃ e : OpenPartialHomeomorph E E, e.source = s ∧ ⇑e = f := by
  have h : IsOpenMap (s.domRestrict f) := by
    intro t ht
    have hs : IsOpen ((Subtype.val : s → E) '' t) := ho.isOpenMap_subtype_val t ht
    change IsOpen ((f ∘ (Subtype.val : s → E)) '' t)
    rw [Set.image_comp,isOpen_iff_mem_nhds]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨e,he,hf⟩ := hl y (by obtain ⟨x,_,rfl⟩ := hy; exact x.property)
    rw [hf,← e.map_nhds_eq he]
    exact image_mem_map (hs.mem_nhds hy)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.toPartialEquiv f s) hl.continuousOn h ho,rfl,rfl⟩

omit [CompleteSpace E] [NormedSpace ℝ E] [CompleteSpace B] [NormedSpace ℂ B] in
theorem uniform_neighborhood {P : B × E → Prop} {K : Set E} (hk : IsCompact K)
    (h : ∀ z ∈ K, ∀ᶠ q in 𝓝 ((0:B),z), P q) :
    ∃ U : Set B, IsOpen U ∧ 0 ∈ U ∧ ∀ b ∈ U, ∀ z ∈ K, P (b,z) := by
  have hs : ({0} : Set B) ×ˢ K ⊆ interior {q | P q} := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    change b = 0 at hb
    subst b
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨U,V,hU,_,h0,hK,hUV⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior hs
  exact ⟨U,hU,h0 rfl,fun b hb z hz => interior_subset (hUV (show (b,z) ∈ U ×ˢ V from
    ⟨hb,hK hz⟩))⟩

omit [CompleteSpace B] [NormedSpace ℂ B] in
theorem uniform_injective {f : B × ℂ → B × ℂ} {K : Set ℂ} (hk : IsCompact K)
    (hb : ∀ q, (f q).1 = q.1) (h₀ : ∀ z, f (0,z) = (0,z))
    (h : IsLocalHomeomorphOn f ({0} ×ˢ K)) :
    ∃ U : Set B, IsOpen U ∧ 0 ∈ U ∧ InjOn f (U ×ˢ K) := by
  let P := fun q : B × ℂ × ℂ => f (q.1,q.2.1) = f (q.1,q.2.2) → q.2.1 = q.2.2
  have hl : ∀ p ∈ K ×ˢ K, ∀ᶠ q in 𝓝 ((0:B),p), P q := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨u,hu,he⟩ := h (0,x) ⟨rfl,hx⟩
    obtain ⟨v,hv,he'⟩ := h (0,y) ⟨rfl,hy⟩
    have h₁ : Continuous (fun q : B × ℂ × ℂ => (q.1,q.2.1)) := by fun_prop
    have h₂ : Continuous (fun q : B × ℂ × ℂ => (q.1,q.2.2)) := by fun_prop
    by_cases hxy : x = y
    · subst y
      filter_upwards [(h₁.continuousAt (x := (0,x,x))).preimage_mem_nhds
        (u.open_source.mem_nhds hu),(h₂.continuousAt (x := (0,x,x))).preimage_mem_nhds
        (u.open_source.mem_nhds hu)] with q hq hq' eq
      rw [he] at eq
      exact congrArg Prod.snd (u.injOn hq hq' eq)
    have hfx : ContinuousAt f (0,x) := he.symm ▸ u.continuousAt hu
    have hfy : ContinuousAt f (0,y) := he'.symm ▸ v.continuousAt hv
    have hne : f (0,x) ≠ f (0,y) := by simp [h₀,hxy]
    have hq := ((hfx.comp (f := fun q : B × ℂ × ℂ => (q.1,q.2.1))
      (h₁.continuousAt (x := (0,x,y)))).sub
        (hfy.comp (f := fun q : B × ℂ × ℂ => (q.1,q.2.2))
          (h₂.continuousAt (x := (0,x,y))))).eventually_ne (sub_ne_zero.mpr hne)
    exact hq.mono fun _ hn heq => (hn (sub_eq_zero.mpr heq)).elim
  obtain ⟨U,hU,hu,hP⟩ := uniform_neighborhood (hk.prod hk) hl
  refine ⟨U,hU,hu,?_⟩
  rintro ⟨b,x⟩ ⟨hm,hx⟩ ⟨c,y⟩ ⟨_,hy⟩ he
  have he' : b = c := (hb (b,x)).symm.trans ((congrArg Prod.fst he).trans (hb (c,y)))
  subst c
  exact Prod.ext rfl (hP b hm (x,y) ⟨hx,hy⟩ he)
end Uniformity

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end


noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000


namespace DiskMotion
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]


variable (l : B →L[ℂ] ℂ) {p : ℂ → ℂ}

theorem small_embedding (h : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ p z) :
    ∃ U : Set B, IsOpen U ∧ 0 ∈ U ∧
      ∃ e : OpenPartialHomeomorph (B × ℂ) (B × ℂ),
        e.source = U ×ˢ ball (0:ℂ) (1/2) ∧ ⇑e = move l p ∧
        ∀ q ∈ e.source, IsUnit (fderiv ℝ (move l p) q) := by
  let K := closedBall (0:ℂ) (1/2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hK : K ⊆ ball (0:ℂ) 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨V,hV,hv,he⟩ := uniform_neighborhood (B := B) hk
    (fun z hz => near_center l (h z (hK hz)))
  have hl : IsLocalHomeomorphOn (move l p) ({0} ×ˢ K) := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    change b = 0 at hb
    subst b
    exact local_regular (smooth l (h z (hK hz)) 0) (he _ hv _ hz)
  obtain ⟨W,hW,hw,hi⟩ := uniform_injective (f := move l p) hk (fun _ => rfl) (by intro z; simp [move]) hl
  let S := (V ∩ W) ×ˢ ball (0:ℂ) (1/2)
  have hS : IsOpen S := (hV.inter hW).prod isOpen_ball
  have hreg (q : B × ℂ) (hq : q ∈ S) : IsUnit (fderiv ℝ (move l p) q) :=
    he q.1 hq.1.1 q.2 (ball_subset_closedBall hq.2)
  have hin : InjOn (move l p) S :=
    by
      intro x hx y hy heq
      exact hi (show x ∈ W ×ˢ K from ⟨hx.1.2,ball_subset_closedBall hx.2⟩)
        (show y ∈ W ×ˢ K from ⟨hy.1.2,ball_subset_closedBall hy.2⟩) heq
  obtain ⟨e,hs,hf⟩ := open_injective hS hin (fun q hq => local_regular
    (smooth l (h q.2 (hK (ball_subset_closedBall hq.2))) q.1) (hreg _ hq))
  exact ⟨V ∩ W,hV.inter hW,⟨hv,hw⟩,e,hs,hf,hs.symm ▸ hreg⟩

section Inverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (e : OpenPartialHomeomorph E E) {x : E}

theorem smooth_inverse (hx : x ∈ e.source) (h : ContDiffAt ℝ ∞ e x)
    (hr : IsUnit (fderiv ℝ e x)) : ContDiffAt ℝ ∞ e.symm (e x) := by
  obtain ⟨u,hu⟩ := hr
  let L := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have hL : HasFDerivAt e (L : E →L[ℝ] E) x := by
    rw [show (L : E →L[ℝ] E) = fderiv ℝ e x from hu]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  apply e.contDiffAt_symm (f₀' := L) (e.map_source hx)
  · rwa [e.left_inv hx]
  · rwa [e.left_inv hx]

theorem analytic_inverse (hx : x ∈ e.source) (h : AnalyticAt ℂ e x)
    (hr : IsUnit (fderiv ℝ e x)) : AnalyticAt ℂ e.symm (e x) := by
  have hd := h.differentiableAt
  rw [hd.fderiv_restrictScalars ℝ] at hr
  have hb : Function.Bijective (fderiv ℂ e x) :=
    (ContinuousLinearMap.isUnit_iff_bijective (f := (fderiv ℂ e x).restrictScalars ℝ)).mp hr
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ e x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  apply e.analyticAt_symm (i := L) (e.map_source hx)
  · rwa [e.left_inv hx]
  · rw [e.left_inv hx]
    rfl
end Inverse

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end


noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000


namespace DiskMotion
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
  {κ : Type} [Fintype κ] {D : CurveDisks X ι}

/-- A finite collection of regions; in each region a single parameter
functional multiplies a smooth perturbation. Distinct regions meet
only where both perturbations are holomorphic. -/
structure Cover (D : CurveDisks X ι) (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℂ B] (κ : Type) where
  index : κ → ι
  U : κ → Set X
  op : ∀ i, IsOpen (U i)
  incl : ∀ i, U i ⊆ (D.d (index i)).inner (1/4)
  all : ∀ x, ∃ i, x ∈ U i
  l : κ → B →L[ℂ] ℂ
  p : κ → ℂ → ℂ
  smooth : ∀ i z, z ∈ ball (0:ℂ) 1 → ContDiffAt ℝ ∞ (p i) z
  overlap : ∀ i j, i ≠ j → ∀ x ∈ U i, x ∈ U j → AnalyticAt ℂ (p i) (D.e (index i) x)

namespace Cover
variable (M : Cover D B κ)

def coordinates (i : κ) := (OpenPartialHomeomorph.refl B).prod (D.e (M.index i))

def F (i : κ) := move (M.l i) (M.p i)

/-- A simultaneous domain for all the moving coordinate changes. -/
structure Embeddings (M : Cover D B κ) where
  V : Set B
  op : IsOpen V
  zero : 0 ∈ V
  e : κ → OpenPartialHomeomorph (B × ℂ) (B × ℂ)
  source : ∀ i, V ×ˢ ball (0:ℂ) (1/2) ⊆ (e i).source
  eq : ∀ i, ⇑(e i) = M.F i
  reg : ∀ i q, q ∈ (e i).source → IsUnit (fderiv ℝ (M.F i) q)

omit [Fintype ι] in
theorem simultaneous : Nonempty M.Embeddings := by
  choose V hV hv e hs he hr using fun i => small_embedding (M.l i) (M.smooth i)
  refine ⟨⟨⋂ i, V i,isOpen_iInter_of_finite hV,mem_iInter.mpr hv,e,?_,he,hr⟩⟩
  intro i
  rw [hs]
  exact Set.prod_mono (iInter_subset V i) Subset.rfl

namespace Embeddings
variable {M} (T : M.Embeddings)

omit [CompleteSpace B] [Fintype ι] [Fintype κ]

theorem point_mem (i : κ) {b : B} (hb : b ∈ T.V) {x : X} (hx : x ∈ M.U i) :
    M.coordinates i (b,x) ∈ (T.e i).source := by
  apply T.source
  exact ⟨hb,ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2)
    (show D.e (M.index i) x ∈ ball (0:ℂ) (1/4) from (M.incl i hx).2)⟩

def chart (i : κ) : OpenPartialHomeomorph (B × X) (B × ℂ) :=
  ((M.coordinates i).trans (T.e i)).restrOpen (T.V ×ˢ M.U i) (T.op.prod (M.op i))

theorem source_eq (i : κ) : (T.chart i).source = T.V ×ˢ M.U i := by
  ext q
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨⟨mem_univ _,(M.incl i h.2).1⟩,T.point_mem i h.1 h.2⟩,h⟩

theorem formula (i : κ) (b : B) (x : X) :
    T.chart i (b,x) = (b,D.e (M.index i) x + M.l i b * M.p i (D.e (M.index i) x)) := by
  change T.e i (M.coordinates i (b,x)) = _
  rw [T.eq]
  rfl
end Embeddings
end Cover

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end


noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000


namespace DiskMotion
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
  {κ : Type} [Fintype κ] {D : CurveDisks X ι}

namespace Cover.Embeddings
variable {M : Cover D B κ} (T : M.Embeddings)

omit [Fintype ι] [Fintype κ]

theorem inverse_analytic (i j : κ) (hij : i ≠ j) {b : B} (hb : b ∈ T.V) {x : X}
    (hi : x ∈ M.U i) (hj : x ∈ M.U j) :
    AnalyticAt ℂ (T.e i).symm (T.chart i (b,x)) := by
  have hs := T.point_mem i hb hi
  apply analytic_inverse (T.e i) hs
  · rw [T.eq]
    exact analytic (M.l i) (M.overlap i j hij x hi hj) b
  · rw [T.eq]
    exact T.reg i _ hs

theorem analytic_transition (i j : κ) {b : B} (hb : b ∈ T.V) {x : X}
    (hi : x ∈ M.U i) (hj : x ∈ M.U j) :
    AnalyticAt ℂ (T.chart j ∘ (T.chart i).symm) (T.chart i (b,x)) := by
  by_cases h : i = j
  · subst j
    have hs : (b,x) ∈ (T.chart i).source := by rw [T.source_eq]; exact ⟨hb,hi⟩
    apply analyticAt_id.congr
    filter_upwards [(T.chart i).open_target.mem_nhds ((T.chart i).map_source hs)] with z hz
    exact ((T.chart i).right_inv hz).symm
  let y := M.coordinates i (b,x)
  have hy : y ∈ (T.e i).source := T.point_mem i hb hi
  have hk : AnalyticAt ℂ (M.coordinates j ∘ (M.coordinates i).symm) y :=
    by
      change AnalyticAt ℂ (fun q : B × ℂ => (q.1,D.w (M.index i) (M.index j) q.2)) y
      have ha : AnalyticAt ℂ (D.w (M.index i) (M.index j)) y.2 :=
        D.analytic (M.index i) (M.index j) (M.incl i hi).1 (M.incl j hj).1
      exact analyticAt_fst.prod (ha.comp (f := fun q : B × ℂ => q.2) analyticAt_snd)
  have ht : AnalyticAt ℂ (T.e j) (M.coordinates j (b,x)) := by
    rw [T.eq]
    exact analytic (M.l j) (M.overlap j i (Ne.symm h) x hj hi) b
  have he : (M.coordinates i).symm y = (b,x) :=
    (M.coordinates i).left_inv ⟨mem_univ _,(M.incl i hi).1⟩
  have hf : AnalyticAt ℂ (T.e j) ((M.coordinates j ∘ (M.coordinates i).symm) y) := by
    rw [Function.comp_apply,he]
    exact ht
  have ha := hf.comp hk
  rw [← (T.e i).left_inv hy] at ha
  exact ha.comp (f := (T.e i).symm) (T.inverse_analytic i j h hb hi hj)

theorem chart_inverse_smooth (i : κ) {b : B} (hb : b ∈ T.V) {x : X} (hi : x ∈ M.U i) :
    ContDiffAt ℝ ∞ (T.e i).symm (T.chart i (b,x)) := by
  have hs := T.point_mem i hb hi
  apply smooth_inverse (T.e i) hs
  · rw [T.eq]
    exact DiskMotion.smooth (M.l i) (M.smooth i _ (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)
      (show D.e (M.index i) x ∈ ball (0:ℂ) (1/4) from (M.incl i hi).2))) b
  · rw [T.eq]
    exact T.reg i _ hs

end Cover.Embeddings

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end


noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000


namespace DiskMotion
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
  {J : Type} [Fintype J] {D : CurveDisks X ι}

open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open LocalDolbeault

/-- Support information for the chosen representatives. -/
structure LocalDirections (D : CurveDisks X ι) (J : Type) where
  a : J → ↥D.forms
  j : J → ι
  V : J → Set X
  inside : ∀ k, tsupport (a k).val ⊆ V k
  op : ∀ k, IsOpen (V k)
  small : ∀ k, V k ⊆ (D.d (j k)).inner (1/4)
  sep : Pairwise fun k m => Disjoint (V k) (V m)

namespace LocalDirections
variable (P : LocalDirections D J)

def rest : Set X := (⋃ k, tsupport (P.a k).val)ᶜ

def domain : ι ⊕ J → Set X
  | .inl i => (D.d i).inner (1/4) ∩ P.rest
  | .inr k => P.V k

def potential (k : J) := extend (D.potential (P.a k) (P.j k))

omit [Fintype J] [Fintype ι] in
theorem hol_outside {k : J} {x : X} (hx : x ∈ P.V k) (ho : x ∈ P.rest) :
    AnalyticAt ℂ (P.potential k) (D.e (P.j k) x) := by
  let i := P.j k
  have hi : x ∈ (D.e i).source := (P.small k hx).1
  have hz : D.e i x ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)
    (show D.e i x ∈ ball (0:ℂ) (1/4) from (P.small k hx).2)
  have h₀ : (P.a k).val =ᶠ[𝓝 ((D.e i).symm (D.e i x))] 0 := by
    rw [(D.e i).left_inv hi]
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => ho (mem_iUnion.mpr ⟨k,h⟩))
  have ht := D.potential_is_primitive (P.a k)
  have hd : ∀ᶠ z in 𝓝 (D.e i x), DifferentiableAt ℂ (P.potential k) z := by
    filter_upwards [isOpen_ball.mem_nhds hz,
      ((D.e i).continuousAt_symm ((D.e i).map_source hi)).eventually h₀] with t ht' hh
    have he : dbar (extend (D.potential (P.a k) i)) t 1 = dbar (fun _ => (0:ℂ)) t 1 := by
      rw [ht.deriv _ _ ht',dbar_eq_zero_of_differentiableAt (differentiableAt_const (0:ℂ))]
      simp [CurveDisks.localForm,hh]
    have hf := hol_difference ((ht.smooth i _ ht').differentiableAt (by simp))
      (differentiableAt_const (0:ℂ)) he
    change DifferentiableAt ℂ (extend (D.potential (P.a k) i)) t
    simp only [sub_zero] at hf
    exact hf
  obtain ⟨s,h₁,h₂,h₃⟩ := _root_.mem_nhds_iff.mp hd
  exact (show DifferentiableOn ℂ (P.potential k) s from fun w hw =>
    (show DifferentiableAt ℂ _ w from h₁ hw).differentiableWithinAt).analyticOnNhd h₂ _ h₃

def cover : Cover D (J → ℂ) (ι ⊕ J) where
  index := Sum.elim id P.j
  U := P.domain
  op := by
    rintro (i|k)
    · exact ((D.d i).open_inner _).inter (isClosed_iUnion_of_finite
        (fun k => isClosed_tsupport (P.a k).val)).isOpen_compl
    · exact P.op k
  incl := by rintro (i|k);exact inter_subset_left;exact P.small k
  all := by
    intro x
    by_cases h : x ∈ ⋃ k, tsupport (P.a k).val
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact ⟨.inr k,P.inside k hk⟩
    exact ⟨.inl (D.index x),D.center x,h⟩
  l := Sum.elim (fun _ => 0) (fun k => ContinuousLinearMap.proj k)
  p := Sum.elim (fun _ => fun _ => 0) P.potential
  smooth := by
    rintro (i|k) _ hz
    · exact contDiffAt_const
    exact (D.potential_is_primitive (P.a k)).smooth (P.j k) _ hz
  overlap := by
    rintro (i|k) j hj x hx hy
    · exact analyticAt_const
    cases j with
    | inl i => exact P.hol_outside hx hy.2
    | inr m =>
      have hkm : k ≠ m := fun he => hj (congrArg Sum.inr he)
      exact (disjoint_left.mp (P.sep hkm) hx hy).elim

end LocalDirections

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end


noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000


namespace DiskMotion
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]
  {J : Type} [Fintype J] {D : CurveDisks X ι}

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open SurfaceMarking

/-- Local product charts of an actual deformation. On a perturbed patch
the second coordinate is z + b_k P_k(z). On the unperturbed part it is z.
The central variation classes are the chosen basis. -/
theorem moving_chart_system [CompactSpace X] [T2Space X] (D : CurveDisks X ι)
    (h : ComplexAtlas X) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) :
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (P : LocalDirections D I) (T : P.cover.Embeddings)
      (β : Module.Basis I ℂ D.tangentAtlas.H1),
      (∀ k, D.classMap (P.a k) = β k) ∧
      (∀ i, (T.chart i).source = T.V ×ˢ P.domain i) ∧
      (∀ i b x, T.chart i (b,x) =
        (b,D.e (P.cover.index i) x + P.cover.l i b * P.cover.p i (D.e (P.cover.index i) x))) ∧
      (∀ i j b, b ∈ T.V → ∀ x ∈ P.domain i, x ∈ P.domain j →
        AnalyticAt ℂ (T.chart j ∘ (T.chart i).symm) (T.chart i (b,x))) ∧
      ∃ L : ((ι → DiskAlgebra) × (I → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles,
        ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ i, x.2 i • D.cocycle (D.potential_is_primitive (P.a i)) := by
  obtain ⟨β,a,V,j,ha,hp,hL⟩ := D.localized_directions h hg h2
  let P : LocalDirections D _ :=
    ⟨a,j,V,fun i => (ha i).2.1,fun i => (ha i).2.2.1,fun i => (ha i).2.2.2,hp⟩
  obtain ⟨T⟩ := P.cover.simultaneous
  exact ⟨P,T,β,fun i => (ha i).1,T.source_eq,T.formula,
    fun i j _ hb _ hi hj => T.analytic_transition i j hb hi hj,hL⟩

end DiskMotion

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
