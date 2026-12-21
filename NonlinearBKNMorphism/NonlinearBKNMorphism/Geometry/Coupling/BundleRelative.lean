import NonlinearBKNMorphism.Geometry.Coupling.RelativeVolume
import NonlinearBKNMorphism.Geometry.Correspondence.CompactProduct

/-!
# Relative integration covers from smooth local trivializations

A chosen smooth parametrization of each fiber need not agree with the
bundle trivializations. Positivity makes it an immersion. The inverse
function theorem then identifies both coordinate systems smoothly on
each individual fiber. No regularity of the choices in the base
variable is used.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Set Filter
open scoped Topology ContDiff Manifold

section Inverse

variable {A V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [FiniteDimensional ℝ V]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

namespace SymplecticSlice
variable (F : SymplecticSlice V Y f s W)

omit [TopologicalSpace S] in
theorem smooth_inverse (c : OpenPartialHomeomorph Y V)
    (hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ (F.incl ∘ c.symm) c.target) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm c.target := by
  let _ := FiniteDimensional.completeSpace ℝ V
  intro z hz
  let y := c.symm z
  let a := chartAt V y
  let b := a y
  let g := a.symm.trans c
  have ha : y ∈ a.source := mem_chart_source _ _
  have hy : y ∈ c.source := c.map_target hz
  have ht : z ∈ g.target := ⟨hz,ha⟩
  have hb : b ∈ g.source := ⟨a.map_source ha,by change a.symm b ∈ c.source; rw [show a.symm b = y from a.left_inv ha];exact hy⟩
  have hab : a.symm b = y := a.left_inv ha
  have hgb : g b = z := by
    change c (a.symm b) = z
    rw [hab]
    exact c.right_inv hz
  have fwd : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ a a.source := contMDiffOn_chart
  have rev : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ a.symm a.target := contMDiffOn_chart_symm
  have hrev := rev.contMDiffAt (a.open_target.mem_nhds (a.map_source ha))
  have hg : ContDiffAt ℝ ∞ g b := contMDiffAt_iff_contDiffAt.mp
    ((hc.contMDiffAt (c.open_source.mem_nhds (show a.symm b ∈ c.source from hb.2))).comp b hrev)
  have eq : (F.incl ∘ c.symm) ∘ g =ᶠ[𝓝 b] F.incl ∘ a.symm := by
    filter_upwards [g.open_source.eventually_mem hb] with t ht
    exact congrArg F.incl (c.left_inv ht.2)
  have h := eq.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,A))
  have hh := (hi.contMDiffAt (c.open_target.mem_nhds
    (show g b ∈ c.target from hgb.symm ▸ hz))).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) F.incl (a.symm b) :=
    (F.smooth _).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hh (hg.differentiableAt (by simp)).mdifferentiableAt,
    mfderiv_eq_fderiv,mfderiv_comp _ hd (hrev.mdifferentiableAt (by simp))] at h
  have inj : Function.Injective (fderiv ℝ g b) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hx : D V A (F.incl ∘ c.symm) (g b) (fderiv ℝ g b v) =
        D V A F.incl (a.symm b) (chartInverse a y v) := DFunLike.congr_fun h v
    rw [hv,map_zero] at hx
    have he := F.immersion _ (hx.symm.trans (map_zero _).symm)
    have e := forward_chartInverse a fwd rev y ha v
    rw [he] at e
    exact e.symm.trans (map_zero (D V V a y))
  let L := (LinearEquiv.ofBijective (fderiv ℝ g b).toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have hi' : ContDiffAt ℝ ∞ g.symm z :=
    g.contDiffAt_symm (f₀' := L) ht ((hg.differentiableAt (by simp)).hasFDerivAt) hg
  refine ContMDiffAt.contMDiffWithinAt ?_
  apply (hrev.comp z (contMDiffAt_iff_contDiffAt.mpr hi')).congr_of_eventuallyEq
  filter_upwards [g.open_target.eventually_mem ht] with t ht
  exact (a.left_inv ht.2).symm

end SymplecticSlice
end Inverse

section ComplexInverse



variable {A V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

local instance inverseRealSmooth : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local instance inverseRealRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

namespace FiberSlice
variable (F : FiberSlice V Y f s W)

omit [TopologicalSpace S] [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y] in
theorem immersion (y : Y) : Function.Injective (D V A F.incl y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have h : 0 < val F.omega y ![v,Complex.I • v] := F.positive.2.2 ⟨y,v⟩ hn
  change 0 < val (Subfibrations.pullTwo V F.incl W) y ![v,Complex.I • v] at h
  rw [val_pull,hv,(val W _).map_coord_zero 0 (by rfl)] at h
  exact h.false

omit [TopologicalSpace S] in
theorem smooth_inverse (c : OpenPartialHomeomorph Y V)
    (hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ (F.incl ∘ c.symm) c.target) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm c.target :=
  F.toSymplecticSlice.smooth_inverse c hc hi

end FiberSlice
end ComplexInverse

namespace RelativeCover
open NzLean.DifferentialGeometry.Bundle214

universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Z] [ChartedSpace V Z] [T2Space Z]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y] [CompactSpace Y]
    {f : X → S} {W : Subfibrations.TwoForm (B × V) X}
    {U : Set S} {e : OpenPartialHomeomorph X (S × Z)}
    (tr : SmoothTrivialization (B := B) (V := V) f U e)
    (F : ∀ s, SymplecticSlice V Y f s W)
    {s : S}

include tr

omit [T2Space Z] [CompactSpace Y] in
theorem in_source (hs : s ∈ U) (y : Y) : (F s).incl y ∈ e.source := by
  rw [tr.source_eq]
  exact show f ((F s).incl y) ∈ U by rw [(F s).projects];exact hs

omit [T2Space Z] [CompactSpace Y] in
theorem over_point (hs : s ∈ U) (y : Y) :
    e ((F s).incl y) = (s,(e ((F s).incl y)).2) :=
  Prod.ext ((tr.over_base _ (in_source tr F hs y)).trans ((F s).projects y)) rfl

theorem coordinates (hs : s ∈ U) :
    ∃ h : Y ≃ₜ Z, (∀ y, h y = (e ((F s).incl y)).2) ∧
      ∀ z, (F s).incl (h.symm z) = e.symm (s,z) := by
  let g (y : Y) := (e ((F s).incl y)).2
  have h (y : Y) : e.symm (s,g y) = (F s).incl y :=
    (congrArg e.symm (over_point tr F hs y)).symm.trans (e.left_inv (in_source tr F hs y))
  have hi : Function.Injective g := by
    intro y z hyz
    exact (F s).e.injective (Subtype.ext (by
      change (F s).incl y = (F s).incl z
      rw [← h y,← h z,hyz]))
  have hu : Function.Surjective g := by
    intro z
    have ht : (s,z) ∈ e.target := by rw [tr.target_eq];exact ⟨hs,trivial⟩
    have hp : f (e.symm (s,z)) = s := by
      rw [← tr.over_base _ (e.map_target ht),e.right_inv ht]
    obtain ⟨y,hy⟩ := (F s).e.surjective ⟨_,hp⟩
    refine ⟨y,?_⟩
    change (e ((F s).incl y)).2 = z
    rw [show (F s).incl y = e.symm (s,z) from congrArg Subtype.val hy, e.right_inv ht]
  let k := Equiv.ofBijective g ⟨hi,hu⟩
  have hc : Continuous k := continuous_iff_continuousAt.mpr fun y =>
    ((e.continuousAt (in_source tr F hs y)).comp ((F s).smooth.continuous.continuousAt)).snd
  refine ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl,fun z => ?_⟩
  have h' := (h (k.symm z)).symm
  rw [show g (k.symm z) = z from k.apply_symm_apply z] at h'
  exact h'

omit [T2Space Z] in
theorem smooth_second [IsManifold 𝓘(ℝ,V) ∞ Z] :
    ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ (fun x => (e x).2) e.source := by
  intro x hx
  let d := chartAt V (e x).2
  let a := chartAt B (e x).1
  have ha : (e x).1 ∈ a.source := mem_chart_source _ _
  have hd : (e x).2 ∈ d.source := mem_chart_source _ _
  have hn := (e.continuousAt hx).preimage_mem_nhds
    ((a.open_source.prod d.open_source).mem_nhds
      (show e x ∈ a.source ×ˢ d.source from ⟨ha,hd⟩))
  have h₀ := ((ContinuousLinearMap.snd ℝ B V).contDiff.contMDiff _).comp x
    ((tr.forward_smooth (e x).1 (e x).2).contMDiffAt
      (inter_mem (e.open_source.mem_nhds hx) hn))
  have hi : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ d.symm d.target := contMDiffOn_chart_symm
  apply ContMDiffAt.contMDiffWithinAt
  apply ((hi.contMDiffAt (d.open_target.mem_nhds (d.map_source hd))).comp x h₀
    (f := fun z => d (e z).2)).congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  exact (d.left_inv hz.2).symm

omit tr

variable {a : S → ℝ} (ha : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ) ∞ a) (hk : tsupport a ⊆ U)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    [IsManifold 𝓘(ℝ,V) ∞ Z]

include tr

omit [T2Space Z] in
include ha hk hf in
theorem weight_regular (w : Z → ℝ) (hw : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ w) :
    ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ) ∞ (fun x => a (f x) * w (e x).2) := by
  intro x
  by_cases hx : x ∈ e.source
  · exact ((ha _).comp x (hf x)).mul ((hw _).comp x
      ((smooth_second tr).contMDiffAt (e.open_source.mem_nhds hx)))
  · have hn : f x ∉ tsupport a := by
      rw [tr.source_eq] at hx
      exact fun h => hx (hk h)
    have hz := notMem_tsupport_iff_eventuallyEq.mp hn
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz.comp_tendsto (hf.continuous.continuousAt (x := x))] with z hz
    exact (congrArg (· * w (e z).2) (show a (f z) = 0 from hz)).trans (zero_mul _)

omit [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace (B × V) X] [ChartedSpace B S] [ChartedSpace V Z] tr in
theorem weight_support (w : Z → ℝ) {x : X} (hx : x ∈ e.source)
    (h : x ∈ tsupport (fun y => a (f y) * w (e y).2)) : (e x).2 ∈ tsupport w := by
  by_contra hn
  have hz := notMem_tsupport_iff_eventuallyEq.mp hn
  apply notMem_tsupport_iff_eventuallyEq.mpr _ h
  filter_upwards [hz.comp_tendsto (e.continuousAt hx).snd] with y hy
  exact (congrArg (a (f y) * ·) (show w (e y).2 = 0 from hy)).trans (mul_zero _)

omit [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z] in
theorem product_chart (s : S) (z : Z) :
    let q := e.trans ((chartAt B s).prod (chartAt V z))
    ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q q.source ∧
      ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q.symm q.target ∧
      ∀ t ∈ q.target, Function.Surjective (D (B × V) (B × V) q.symm t) := by
  intro q
  have h : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q q.source := tr.forward_smooth s z
  have h' : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q.symm q.target :=
    (tr.inverse_smooth s z).mono (fun _ ht => ⟨ht.1.1,ht.1.2,ht.2⟩)
  refine ⟨h,h',fun t ht v => ?_⟩
  have hv := chartInverse_forward q h h' _ (q.map_target ht) v
  unfold chartInverse at hv
  rw [q.right_inv ht] at hv
  exact ⟨_,hv⟩

omit tr

variable [FiniteDimensional ℝ V]

include tr ha hk hf

theorem make_patch (hs : s ∈ U) (D₀ : Set S) (hD : IsOpen D₀) (hsub : D₀ ⊆ U)
    (z : Z) (w : Z → ℝ) (hw : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ w)
    (hw' : tsupport w ⊆ (chartAt V z).source) :
    ∃ P : RelativePatch F ((chartAt B s).restrOpen D₀ hD),
      P.weight = fun x => a (f x) * w (e x).2 := by
  classical
  let q := (chartAt B s).restrOpen D₀ hD
  let l := chartAt V z
  let d := e.trans ((chartAt B s).prod l)
  have hU (b) (hb : b ∈ q.target) : q.symm b ∈ U := hsub (q.map_target hb).2
  let h (b : B) := if hb : b ∈ q.target then (coordinates tr F (hU b hb)).choose
    else (coordinates tr F hs).choose
  have he (b : B) (hb : b ∈ q.target) :
      (∀ y, h b y = (e ((F (q.symm b)).incl y)).2) ∧
        ∀ v, (F (q.symm b)).incl ((h b).symm v) = e.symm (q.symm b,v) := by
    rw [show h b = _ from dite_eq_left hb]
    exact (coordinates tr F (hU b hb)).choose_spec
  let c (b) := (h b).transOpenPartialHomeomorph l
  have hd : q.target ×ˢ l.target ⊆ d.target := by
    intro t ht
    refine ⟨⟨ht.1.1,ht.2⟩,?_⟩
    rw [tr.target_eq]
    exact ⟨hU _ ht.1,trivial⟩
  have hp : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ d.symm (q.target ×ˢ l.target) :=
    (product_chart tr s z).2.1.mono hd
  have hfwd (b : B) (hb : b ∈ q.target) :
      ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (c b) (c b).source := by
    have h₀ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,B × V) ∞ (F (q.symm b)).incl := (F (q.symm b)).smooth
    have hr : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (h b) := by
      rw [funext (he b hb).1]
      intro y
      have h₁ := in_source tr F (hU b hb) y
      exact ((smooth_second tr).contMDiffAt (e.open_source.mem_nhds h₁)).comp y (h₀ y)
    have hl : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ l l.source := contMDiffOn_chart
    exact hl.comp hr.contMDiffOn (fun _ hy => hy)
  have hback (b : B) (hb : b ∈ q.target) :
      ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (c b).symm (c b).target := by
    apply (F (q.symm b)).smooth_inverse (c b) (hfwd b hb)
    have h₁ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,B × V) ∞ (Prod.mk b) :=
      contMDiff_const.prodMk_space contMDiff_id
    apply (hp.comp h₁.contMDiffOn (s := (c b).target) (fun _ hz => ⟨hb,hz⟩)).congr
    intro v _
    exact (he b hb).2 (l.symm v)
  have := (coordinates tr F hs).choose.compactSpace
  refine ⟨{
    O := l.target
    fiber := l.open_target
    c := c
    target := fun _ _ => rfl
    forward := hfwd
    backward := hback
    p := d.symm
    smooth := hp
    onto := fun t ht => (product_chart tr s z).2.2 t (hd ht)
    param := fun b hb v _ => ((he b hb).2 (l.symm v)).symm
    weight := fun x => a (f x) * w (e x).2
    regular := weight_regular tr ha hk hf w hw
    K := l '' tsupport w
    compact := (isClosed_tsupport w).isCompact.image_of_continuousOn (l.continuousOn.mono hw')
    inside := image_subset_iff.mpr (fun _ h₁ => l.map_source (hw' h₁))
    support := ?_ },rfl⟩
  intro b hb y hy
  have h₁ : h b y ∈ tsupport w := by
    rw [(he b hb).1]
    exact weight_support w (in_source tr F (hU b hb) y) hy
  exact ⟨hw' h₁, h b y, h₁, rfl⟩

omit tr ha hk hf

variable [FiniteDimensional ℝ B] [T2Space S] [SecondCountableTopology S]
    [IsManifold 𝓘(ℝ,B) ∞ S]

include tr hf in
theorem of_trivialization (hs : s ∈ U) :
    ∃ q : OpenPartialHomeomorph S B, s ∈ q.source ∧ Nonempty (RelativeCover F q) := by
  classical
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace B S
  have : CompactSpace Z := (coordinates tr F hs).choose.compactSpace
  obtain ⟨a,ha,ha',_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,B)
    tr.open_base.isClosed_compl (isClosed_singleton (X := S) (x := s))
    (by simpa using hs) (n := ⊤)
  have hk : tsupport a ⊆ U := by
    intro x hx
    by_contra hn
    have h : ∀ᶠ y in 𝓝 x, a y = 0 := ha.filter_mono (nhds_le_nhdsSet hn)
    exact notMem_tsupport_iff_eventuallyEq.mpr h hx
  rw [nhdsSet_singleton] at ha'
  obtain ⟨D₀,hsub,hD,hm⟩ := mem_nhds_iff.mp (ha'.and (tr.open_base.eventually_mem hs))
  let q := (chartAt B s).restrOpen D₀ hD
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Z => (chartAt V z).source) (fun z => (chartAt V z).open_source)
    (fun z _ => mem_iUnion.mpr ⟨z,mem_chart_source V z⟩)
  let r := Fintype.equivFin (↥t)
  let z (i) := (r.symm i).val
  have he (x : Z) : ∃ i, x ∈ (chartAt V (z i)).source := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨r ⟨i,hi⟩,by simpa [z] using hx⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,V) isClosed_univ
    (fun i => (chartAt V (z i)).source) (fun _ => (chartAt V _).open_source)
    (fun x _ => mem_iUnion.mpr (he x))
  choose P hp using fun i =>
    make_patch tr F a.contMDiff hk hf hs D₀ hD (fun _ hy => (hsub hy).2) (z i)
      (w i) (w i).contMDiff (hw i)
  refine ⟨q,⟨mem_chart_source B s,hm⟩,⟨⟨_,P,?_,?_,?_⟩⟩⟩
  · exact (contMDiffOn_chart (I := 𝓘(ℝ,B)) (x := s)).mono fun _ h => h.1
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (x := s)).mono fun _ h => h.1
  intro x hx
  simp only [hp, (show a (f x) = 1 from (hsub hx.2).1), one_mul]
  exact w.sum_finsupport' _ (mem_univ _) (Finset.subset_univ _)

include hf in
theorem of_smooth_bundle (triv : ∀ s, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Z)),
    s ∈ U ∧ SmoothTrivialization (B := B) (V := V) f U e) :
    HasRelativeCovers (B := B) F := by
  intro s
  obtain ⟨_,_,hs,tr⟩ := triv s
  exact of_trivialization tr F hf hs

end RelativeCover

open NzLean.ComplexGeometry.Definition21
universe u v w z r

section RealBundle

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [T2Space S] [SecondCountableTopology S]
    [TopologicalSpace Z] [ChartedSpace V Z] [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [SecondCountableTopology Z]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y] [CompactSpace Y]
    (P : ComplexFiberBundleOver B V X S Z) {W : Subfibrations.TwoForm (B × V) X}
    (F : ∀ s, SymplecticSlice V Y P.f s W)

local instance bundleRelativeSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance bundleRelativeRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- Ordinary smooth local trivializations suffice for all the
relative integration data. The fiber parametrizations can be
chosen independently at different points of the base. -/
theorem bundle_symplectic_covers : HasRelativeCovers (B := B) F :=
  RelativeCover.of_smooth_bundle F P.smooth P.locallyTrivial

end RealBundle



variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [T2Space S] [SecondCountableTopology S]
    [TopologicalSpace Z] [ChartedSpace V Z] [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [SecondCountableTopology Z]
    [TopologicalSpace Y] [ChartedSpace V Y] [CompactSpace Y] [IsManifold 𝓘(ℂ,V) 1 Y]
    (P : ComplexFiberBundleOver B V X S Z) {W : Subfibrations.TwoForm (B × V) X}
    (F : ∀ s, FiberSlice V Y P.f s W)

local instance complexCoverSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance complexCoverRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local instance complexCoverFiber : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y

/-- Ordinary smooth local trivializations suffice for all the
relative integration data. The complex fiber parametrizations can be
chosen independently at different points of the base. -/
theorem bundle_relative_covers : HasRelativeCovers (B := B) (fun s => (F s).toSymplecticSlice) :=
  bundle_symplectic_covers P _

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [PreconnectedSpace S]

theorem bundle_volume_constant (hs : Subfibrations.SmoothTwo W) (hc : Subfibrations.ClosedTwo W)
    (s t : S) : (F s).volume = (F t).volume := by
  rw [← (F s).toSymplecticSlice_volume, ← (F t).toSymplecticSlice_volume]
  exact volume_constant P.smooth hs hc (bundle_relative_covers P F) s t

variable [ConnectedSpace Z] [Nonempty Y] {L : X → B →L[ℝ] (B × V)} {M : X → TwoForm B}

/-- Both fiber integral formulas and the constant normalizing factor
for a smooth bundle with connected compact fibers. -/
theorem bundle_minimal_coupling_mean
    (hs : Subfibrations.SmoothTwo W) (hc : Subfibrations.ClosedTwo W)
    (orth : ∀ x a v, D (B × V) B P.f x v = 0 → val W x ![L x a,v] = 0)
    (hL : Subfibrations.SmoothTwo (total (B × V) P.f (block W L)))
    (hM : Subfibrations.SmoothTwo (total (B × V) P.f M))
    (cover : HamiltonianCover V P.f W L M)
    (mean : ∀ s, (F s).MeanZero M) (s₀ : S) :
    0 < (F s₀).volume ∧ (∀ s, (F s).volume = (F s₀).volume) ∧
    ∃! ζ : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo ζ ∧
      (∀ x u v, val W x ![L x u,L x v] + M x ![u,v] = val ζ (P.f x) ![u,v]) ∧
      ∀ s u v, val ζ s ![u,v] = (F s₀).volume⁻¹ * (F s).mixedPush L u v ∧
        val ζ s ![u,v] = (((Module.finrank ℂ V : ℝ) + 1) * (F s₀).volume)⁻¹ *
          (F s).powerPush L u v :=
  minimal_coupling_constant_mean (bundle_submersion P) hs hc orth hL hM cover F mean
    (bundle_relative_covers P F) s₀

end NonlinearBKNMorphism.Coupling.Global

