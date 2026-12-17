import ComplexFiberBundle.Geometry.HodgeVariation.CompactDisplacementEstimates
import ComplexFiberBundle.Geometry.HodgeVariation.NormalizingScales
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
open MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

set_option maxHeartbeats 2400000

universe u v

variable {S : Type v} [TopologicalSpace S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A : Opens V}
  {C : A → Curve.{u,v} S} {a : A}

open Presentation
variable {ι : Type*} {p : Ultrafilter ι}

/-- A net of holomorphic comparisons between fibers, converging
to the identity on the central fiber in the given markings. -/
structure Approach (C : A → Curve.{u,v} S) (a : A) (p : Ultrafilter ι) where
  b : ι → A
  c : ι → A
  f : ι → S ≃ₜ S
  hb : Tendsto b (p : Filter ι) (𝓝 a)
  hc : Tendsto c (p : Filter ι) (𝓝 a)
  hol : ∀ᶠ n in (p : Filter ι),
    HolomorphicMap ((C (c n)).mark ∘ f n ∘ (C (b n)).mark.symm)
  joint : ∀ s : S, Tendsto (fun z : ι × S => f z.1 z.2)
    ((p : Filter ι) ×ˢ 𝓝 s) (𝓝 s)

omit [NormedSpace ℂ V] in
theorem cores [CompactSpace S] [T2Space S] :
    ∃ (J : Finset (C a).X) (K : (C a).X → Set S),
      (∀ i, IsCompact (K i) ∧ K i ⊆ domain (C := C) (a := a) i) ∧
      ∀ s : S, ∃ i ∈ J, s ∈ interior (K i) := by
  have h (i : (C a).X) : domain (C := C) (a := a) i ∈ 𝓝 ((C a).mark.symm i) := by
    apply (C a).mark.continuous.continuousAt.preimage_mem_nhds
    rw [Homeomorph.apply_symm_apply]
    exact (chartAt ℂ i).open_source.mem_nhds (mem_chart_source ℂ i)
  choose K hK hK' hK'' using fun i => exists_mem_nhds_isClosed_subset (h i)
  have hv : (univ : Set S) ⊆ ⋃ i, interior (K i) := by
    intro s _
    exact mem_iUnion.mpr ⟨(C a).mark s,mem_interior_iff_mem_nhds.mpr
      (by simpa only [Homeomorph.symm_apply_apply] using hK ((C a).mark s))⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hv
  exact ⟨J,K,fun i => ⟨(hK' i).isCompact,hK'' i⟩,fun s => by
    simpa only [mem_iUnion,exists_prop] using hJ (mem_univ s)⟩

namespace Approach
variable (P : Presentation C a) (M : Approach C a p)

def base (n : ι) := (M.c n).val - (M.b n).val

def delta (i : (C a).X) (n : ι) (s : S) : ℂ :=
  coordinate C (P.e i) (M.c n,M.f n s) - coordinate C (P.e i) (M.b n,s)

omit [NormedSpace ℂ V] in
theorem src (s : S) : Tendsto (fun z : ι × S => (M.b z.1,z.2))
    ((p : Filter ι) ×ˢ 𝓝 s) (𝓝 (a,s)) :=
  (M.hb.comp tendsto_fst).prodMk_nhds tendsto_snd

omit [NormedSpace ℂ V] in
theorem dst (s : S) : Tendsto (fun z : ι × S => (M.c z.1,M.f z.1 z.2))
    ((p : Filter ι) ×ˢ 𝓝 s) (𝓝 (a,s)) :=
  (M.hc.comp tendsto_fst).prodMk_nhds (M.joint s)

theorem ready (i : (C a).X) (s : S) (hs : s ∈ domain (C := C) (a := a) i) :
    ∀ᶠ z in (p : Filter ι) ×ˢ 𝓝 s,
      (C (M.b z.1)).mark z.2 ∈ (P.e i (M.b z.1)).source ∧
      (C (M.c z.1)).mark (M.f z.1 z.2) ∈ (P.e i (M.c z.1)).source ∧
      ContinuousAt (M.delta P i z.1) z.2 := by
  have h := P.at_source i s hs
  filter_upwards [(M.src s).eventually h,(M.dst s).eventually h] with z hz hz'
  have hu : ContinuousAt (fun s => (M.b z.1,s)) z.2 :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have hv : ContinuousAt (fun s => (M.c z.1,M.f z.1 s)) z.2 :=
    continuousAt_const.prodMk_nhds (M.f z.1).continuous.continuousAt
  exact ⟨hz.1.1,hz'.1.1,(hz'.2.comp (f := fun s => (M.c z.1,M.f z.1 s)) hv).sub
    (hz.2.comp (f := fun s => (M.b z.1,s)) hu)⟩

theorem normalize [CompactSpace S] [T2Space S]
    (hn : ∀ᶠ n in (p : Filter ι), ¬ (M.c n = M.b n ∧ M.f n = Homeomorph.refl S)) :
    ∃ (J : Finset (C a).X) (K : (C a).X → Set S) (r : ι → ℂ),
      (∀ i, IsCompact (K i) ∧ K i ⊆ domain (C := C) (a := a) i) ∧
      (∀ s : S, ∃ i ∈ J, s ∈ interior (K i)) ∧
      ∀ᶠ n in (p : Filter ι),
       (‖r n • M.base n‖ ≤ 1 ∧ (∀ i ∈ J, ∀ s ∈ K i, ‖r n * M.delta P i n s‖ ≤ 1)) ∧
        (‖r n • M.base n‖ = 1 ∨ ∃ i ∈ J, ∃ s ∈ K i, ‖r n * M.delta P i n s‖ = 1) := by
  obtain ⟨J,K,hK,hJ⟩ := cores (a := a) (C := C)
  have h (i : (C a).X) := tube (Q := fun n s =>
      (C (M.b n)).mark s ∈ (P.e i (M.b n)).source ∧
      (C (M.c n)).mark (M.f n s) ∈ (P.e i (M.c n)).source ∧
      ContinuousAt (M.delta P i n) s) (p := (p : Filter ι)) (hK i).1
    (fun s hs => M.ready P i s ((hK i).2 hs))
  have hc (i : (C a).X) (_ : i ∈ J) : ∀ᶠ n in (p : Filter ι),
      ContinuousOn (M.delta P i n) (K i) :=
    (h i).mono fun _ hi s hs => (hi s hs).2.2.continuousWithinAt
  have hh := (eventually_all_finset J).mpr (fun i _ => h i)
  have hd : ∀ᶠ n in (p : Filter ι), M.base n ≠ 0 ∨
      ∃ i ∈ J, ∃ s ∈ K i, M.delta P i n s ≠ 0 := by
    filter_upwards [hn,hh] with n hn' hh'
    by_cases hb : M.base n = 0
    · have he : M.c n = M.b n := Subtype.ext (sub_eq_zero.mp hb)
      right
      by_contra! hf
      apply hn'
      refine ⟨he,Homeomorph.ext fun s => ?_⟩
      obtain ⟨i,hi,hs⟩ := hJ s
      have ht := interior_subset hs
      have ha := hh' i hi s ht
      have hz := sub_eq_zero.mp (hf i hi s ht)
      rw [he] at ha hz
      exact (C (M.b n)).mark.injective ((P.e i (M.b n)).injOn ha.2.1 ha.1 hz)
    · exact Or.inl hb
  obtain ⟨r,hr⟩ := scales J K M.base (M.delta P) (fun i _ => (hK i).1) hc hd
  exact ⟨J,K,r,hK,hJ,hr⟩

end Approach

namespace Approach
variable (P : Presentation C a) (M : Approach C a p) (r : ι → ℂ)

def inChart (i : (C a).X) (n : ι) (z : ℂ) :=
  r n * M.delta P i n (MarkedSeparation.lift C (P.e i) (M.b n,z))

def LimitAt (i : (C a).X) (s : S) (l : ℂ) : Prop :=
  Tendsto (fun z => r z.1 * M.delta P i z.1 z.2) ((p : Filter ι) ×ˢ 𝓝 s) (𝓝 l)

theorem lift_limit {i x : (C a).X} (hx : x ∈ (chartAt ℂ i).source) :
    Tendsto (fun z : ι × ℂ => MarkedSeparation.lift C (P.e i) (M.b z.1,z.2))
      ((p : Filter ι) ×ˢ 𝓝 (chartAt ℂ i x)) (𝓝 ((C a).mark.symm x)) := by
  have h := (P.target i x hx).self_of_nhds.2.tendsto.comp
    ((M.hb.comp (tendsto_fst (g := 𝓝 (chartAt ℂ i x)))).prodMk_nhds tendsto_snd)
  simpa only [Function.comp_def,MarkedSeparation.lift,P.center,(chartAt ℂ i).left_inv hx]
    using h

theorem at_chart {i x : (C a).X} (hx : x ∈ (chartAt ℂ i).source) :
    ∀ᶠ z in (p : Filter ι) ×ˢ 𝓝 (chartAt ℂ i x),
      AnalyticAt ℂ (M.inChart P r i z.1) z.2 := by
  let L := fun z : ι × ℂ => MarkedSeparation.lift C (P.e i) (M.b z.1,z.2)
  let q := (p : Filter ι) ×ˢ 𝓝 (chartAt ℂ i x)
  have ht : Tendsto (fun z : ι × ℂ => (M.b z.1,z.2)) q (𝓝 (a,chartAt ℂ i x)) :=
    (M.hb.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hl : Tendsto (fun z : ι × ℂ => (z.1,L z)) q
      ((p : Filter ι) ×ˢ 𝓝 ((C a).mark.symm x)) :=
    tendsto_fst.prodMk (M.lift_limit P hx)
  have h := P.source i x hx
  filter_upwards [ht.eventually (P.target i x hx),tendsto_fst.eventually M.hol,
    ((M.src _).comp hl).eventually h,((M.dst _).comp hl).eventually h]
    with z hz hf hu hv
  let n := z.1
  let b := M.b n
  let c := M.c n
  let e := P.e i b
  let F := ((C b).mark.symm.trans (M.f n)).trans (C c).mark
  have hs : Adapted e (e.symm z.2) := by
    have he : Adapted e ((C b).mark ((C b).mark.symm (e.symm z.2))) := hu.1
    rwa [Homeomorph.apply_symm_apply] at he
  have hd : Adapted (P.e i c) (F (e.symm z.2)) := hv.1
  have ha := (adapted_iff (f := F) hs hd).mpr (hf _)
  rw [e.right_inv hz.1] at ha
  have hb : AnalyticAt ℂ (fun w => r n * (P.e i c (F (e.symm w)) - w)) z.2 :=
    analyticAt_const.mul (ha.sub analyticAt_id)
  apply hb.congr
  filter_upwards [e.open_target.mem_nhds hz.1] with w hw
  change r n * (P.e i c (F (e.symm w)) - w) =
    r n * (P.e i c (F (e.symm w)) - e ((C b).mark ((C b).mark.symm (e.symm w))))
  rw [Homeomorph.apply_symm_apply,e.right_inv hw]

theorem first_limit {i : (C a).X} {s : S} (hs : s ∈ domain (C := C) (a := a) i)
    {K : Set S} (hk : s ∈ interior K)
    (hb : ∀ᶠ n in (p : Filter ι), ∀ t ∈ K, ‖r n * M.delta P i n t‖ ≤ 1) :
    ∃ l, M.LimitAt P r i s l := by
  let x := (C a).mark s
  let w := chartAt ℂ i x
  let q := (p : Filter ι) ×ˢ 𝓝 w
  have hx : x ∈ (chartAt ℂ i).source := hs
  have hl : Tendsto (fun z : ι × ℂ => MarkedSeparation.lift C (P.e i) (M.b z.1,z.2)) q
      (𝓝 s) := by
    simpa only [x,Homeomorph.symm_apply_apply] using M.lift_limit P hx
  have hu : ∀ᶠ z in q, AnalyticAt ℂ (M.inChart P r i z.1) z.2 ∧
      ‖M.inChart P r i z.1 z.2‖ ≤ 1 := by
    filter_upwards [M.at_chart P r hx,tendsto_fst.eventually hb,
      hl (mem_interior_iff_mem_nhds.mp hk)] with z hz hz' hz''
    exact ⟨hz,hz' _ hz''⟩
  obtain ⟨l,hl'⟩ := scalar_limit (H := M.inChart P r i) hu
  have hv : Tendsto (fun z : ι × S => coordinate C (P.e i) (M.b z.1,z.2))
      ((p : Filter ι) ×ˢ 𝓝 s) (𝓝 w) := by
    have h := (P.at_source i s hs).self_of_nhds.2.tendsto.comp (M.src s)
    rw [P.at_center] at h
    exact h
  refine ⟨l,(hl'.comp (tendsto_fst.prodMk hv)).congr' ?_⟩
  filter_upwards [(M.src s).eventually (P.at_source i s hs)] with z hz
  have hz' : (C (M.b z.1)).mark z.2 ∈ (P.e i (M.b z.1)).source := hz.1.1
  simp only [Function.comp_def,inChart,MarkedSeparation.lift,coordinate,
    (P.e i (M.b z.1)).left_inv hz',Homeomorph.symm_apply_apply]

theorem chart_limit {i : (C a).X} {z : ℂ} {s : S} {l : ℂ}
    (h : M.LimitAt P r i s l)
    (hl : Tendsto (fun t : ι × ℂ => MarkedSeparation.lift C (P.e i) (M.b t.1,t.2))
      ((p : Filter ι) ×ˢ 𝓝 z) (𝓝 s)) :
    Tendsto (fun t => M.inChart P r i t.1 t.2) ((p : Filter ι) ×ˢ 𝓝 z) (𝓝 l) := by
  unfold LimitAt at h
  have h₁ := h.comp (tendsto_fst.prodMk hl)
  simpa only [Function.comp_def,inChart] using h₁

theorem target_limit {i : (C a).X} {z : ℂ} (hz : z ∈ (chartAt ℂ i).target) :
    Tendsto (fun t : ι × ℂ => MarkedSeparation.lift C (P.e i) (M.b t.1,t.2))
      ((p : Filter ι) ×ˢ 𝓝 z) (𝓝 ((C a).mark.symm ((chartAt ℂ i).symm z))) := by
  simpa only [(chartAt ℂ i).right_inv hz] using
    M.lift_limit P (i := i) (x := (chartAt ℂ i).symm z) ((chartAt ℂ i).map_target hz)

theorem analytic_field {i : (C a).X} {v : (C a).X → ℂ}
    (hv : ∀ y ∈ (chartAt ℂ i).source, M.LimitAt P r i ((C a).mark.symm y) (v y))
    (x : (C a).X) (hx : x ∈ (chartAt ℂ i).source) :
    AnalyticAt ℂ (v ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) := by
  refine analytic_of_joint (p := (p : Filter ι)) (H := M.inChart P r i)
    (f := v ∘ (chartAt ℂ i).symm) (x := chartAt ℂ i x) (M.at_chart P r hx) ?_
  have ht := (chartAt ℂ i).open_target.mem_nhds ((chartAt ℂ i).map_source hx)
  filter_upwards [ht] with z hz
  have hy := (chartAt ℂ i).map_target hz
  exact M.chart_limit P r (i := i) (z := z) (hv _ hy) (M.target_limit P (i := i) (z := z) hz)

end Approach

namespace Approach
variable (P : Presentation C a) (M : Approach C a p) (r : ι → ℂ)

/-- Transform a scaled displacement through an actual relative
transition. Both the change in parameter and in fiber enter the limit. -/
theorem transform {u : V} (hu : Tendsto (fun n => r n • M.base n) (p : Filter ι) (𝓝 u))
    {i j x : (C a).X} (hx : x ∈ (chartAt ℂ i).source) (hy : x ∈ (chartAt ℂ j).source)
    {l : ℂ} (hl : M.LimitAt P r i ((C a).mark.symm x) l) :
    M.LimitAt P r j ((C a).mark.symm x)
      (P.basePart i j x u + deriv (chartAt ℂ j ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) * l) := by
  obtain ⟨G,L,hL,hL',hG⟩ := P.transition i j x hx hy
  let s := (C a).mark.symm x
  let q := (p : Filter ι) ×ˢ 𝓝 s
  let T := fun z : A × S => (z.1.val,coordinate C (P.e i) z)
  have hc : Tendsto T (𝓝 (a,s)) (𝓝 (a.val,chartAt ℂ i x)) := by
    have h := (P.source i x hx).self_of_nhds.2.tendsto
    rw [P.at_center,Homeomorph.apply_symm_apply] at h
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.prodMk_nhds h
  let F := fun z : ι × S => T (M.c z.1,M.f z.1 z.2)
  let H := fun z : ι × S => T (M.b z.1,z.2)
  have hf : Tendsto F q (𝓝 (a.val,chartAt ℂ i x)) := hc.comp (M.dst s)
  have hh : Tendsto H q (𝓝 (a.val,chartAt ℂ i x)) := hc.comp (M.src s)
  have hw : Tendsto (fun z => r z.1 • (F z - H z)) q (𝓝 (u,l)) :=
    (hu.comp tendsto_fst).prodMk_nhds hl
  have ht := strict_limit (r := fun z => r z.1) hL hf hh hw
  rw [hL'] at ht
  refine ht.congr' ?_
  filter_upwards [(M.dst s).eventually hG,(M.src s).eventually hG] with z hz hz'
  exact congrArg (r z.1 * ·) (congrArg₂ (· - ·) hz hz')

theorem linearize {u : V} (hu : Tendsto (fun n => r n • M.base n) (p : Filter ι) (𝓝 u))
    (h : ∀ s : S, ∃ i : (C a).X, s ∈ domain (C := C) (a := a) i ∧
      ∃ l, M.LimitAt P r i s l) :
    ∃ v, P.Linearized u v ∧
      ∀ (i : (C a).X) (s : S), s ∈ domain (C := C) (a := a) i →
        M.LimitAt P r i s (v i ((C a).mark s)) := by
  have he (i x : (C a).X) : ∃ l, x ∈ (chartAt ℂ i).source →
      M.LimitAt P r i ((C a).mark.symm x) l := by
    by_cases hx : x ∈ (chartAt ℂ i).source
    · obtain ⟨j,hj,l,hl⟩ := h ((C a).mark.symm x)
      change (C a).mark ((C a).mark.symm x) ∈ (chartAt ℂ j).source at hj
      rw [Homeomorph.apply_symm_apply] at hj
      exact ⟨_,fun _ => M.transform P r hu hj hx hl⟩
    · exact ⟨0,fun hx' => False.elim (hx hx')⟩
  choose v hv using he
  refine ⟨v,⟨fun i => M.analytic_field P r (hv i),fun i j x hx hy => ?_⟩,?_⟩
  · exact tendsto_nhds_unique (M.transform P r hu hx hy (hv i x hx)) (hv j x hy)
  · intro i s hs
    simpa only [Homeomorph.symm_apply_apply] using hv i ((C a).mark s) hs

end Approach

namespace Approach
variable (P : Presentation C a) (M : Approach C a p) (r : ι → ℂ)

/-- A nontrivial net produces a nonzero solution to the linearized
transition law on the whole central curve. -/
theorem obstruction [CompactSpace S] [T2Space S] [FiniteDimensional ℂ V]
    (hn : ∀ᶠ n in (p : Filter ι), ¬ (M.c n = M.b n ∧ M.f n = Homeomorph.refl S)) :
    ∃ u v, P.Linearized u v ∧
      ¬ (u = 0 ∧ ∀ i x : (C a).X, x ∈ (chartAt ℂ i).source → v i x = 0) := by
  obtain ⟨J,K,r,hK,hJ,hr⟩ := M.normalize P hn
  let _ := FiniteDimensional.proper ℂ V
  obtain ⟨u,hu⟩ := ball_limit (f := fun n => r n • M.base n)
    (hr.mono fun _ h => h.1.1)
  have hl (s : S) : ∃ i : (C a).X, s ∈ domain (C := C) (a := a) i ∧
      ∃ l, M.LimitAt P r i s l := by
    obtain ⟨i,hi,hs⟩ := hJ s
    have hs' := (hK i).2 (interior_subset hs)
    exact ⟨i,hs',M.first_limit P r hs' hs (hr.mono fun _ h => h.1.2 i hi)⟩
  obtain ⟨v,hv,hv'⟩ := M.linearize P r hu hl
  refine ⟨u,v,hv,?_⟩
  rintro ⟨rfl,hv₀⟩
  have hb (i : (C a).X) : ∀ᶠ n in (p : Filter ι), ∀ s ∈ K i, ‖r n * M.delta P i n s‖ < 1 := by
    refine tube (Q := fun n s => ‖r n * M.delta P i n s‖ < 1) (hK i).1 ?_
    intro s hs
    have hs' := (hK i).2 hs
    have hd := hv' i s hs'
    rw [hv₀ i _ hs'] at hd
    exact (show Tendsto _ _ (𝓝 (0:ℂ)) from hd).norm (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))
  have h₁ : ∀ᶠ n in (p : Filter ι), ‖r n • M.base n‖ < 1 :=
    hu.norm (gt_mem_nhds (show ‖(0 : V)‖ < 1 by simp))
  have h₂ := (eventually_all_finset J).mpr fun i _ => hb i
  obtain ⟨n,hn₁,hn₂,hn₃⟩ := (hr.and (h₁.and h₂)).exists
  rcases hn₁.2 with h|⟨i,hi,s,hs,h⟩
  · exact hn₂.ne h
  · exact (hn₃ i hi s hs).ne h

/-- Kodaira--Spencer injectivity excludes nontrivial comparisons
converging to the identity. No global orbit assumption is needed. -/
theorem rigidity [CompactSpace S] [T2Space S] [FiniteDimensional ℂ V] {g : ℕ}
    (hg : HasGenus S g) (h2 : 2 ≤ g) (hi : P.InjectiveKS) :
    ∀ᶠ n in (p : Filter ι), M.c n = M.b n ∧ M.f n = Homeomorph.refl S := by
  by_contra hn
  have hf : ∀ᶠ n in (p : Filter ι), ¬ (M.c n = M.b n ∧ M.f n = Homeomorph.refl S) :=
    Ultrafilter.eventually_not.mpr hn
  obtain ⟨u,v,hv,hv'⟩ := M.obstruction P hf
  exact hv' (P.linearized_zero hg h2 hi hv)

end Approach

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
end
