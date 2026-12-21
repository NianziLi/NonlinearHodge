import NonlinearBKNMorphism.Analysis.HarmonicMaps.RiemannianExponentialExpansion
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.Clopen
noncomputable section
open Set Filter
open scoped Topology unitInterval
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
variable {X : Type*} [TopologicalSpace X] {Y : Type*}
    {f : X → Y} {γ : I → Y} {x : X} {s t : I}

def PrefixLift (f : X → Y) (γ : I → Y) (x : X) (s : I) (c : I → X) : Prop :=
  ContinuousOn c (Iic s) ∧ c 0 = x ∧ EqOn (f ∘ c) γ (Iic s)

lemma PrefixLift.mono {c : I → X} (h : PrefixLift f γ x s c) (ht : t ≤ s) :
    PrefixLift f γ x t c :=
  ⟨h.1.mono (Iic_subset_Iic.mpr ht),h.2.1,h.2.2.mono (Iic_subset_Iic.mpr ht)⟩

lemma PrefixLift.extend {c : I → X} (h : PrefixLift f γ x s c)
    {k : I → X} {U : Set I} (hs : s ∈ U) (ht : t ∈ U) (hU : U.OrdConnected)
    (hc : ContinuousOn k U) (hk : EqOn (f ∘ k) γ U) (he : k s = c s) :
    ∃ d, PrefixLift f γ x t d := by
  classical
  rcases le_total t s with hts|hst
  · exact ⟨c,h.mono hts⟩
  let d : I → X := fun r => if r ≤ s then c r else k r
  have hc' : ContinuousOn d (Iic t) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_if_le (continuous_subtype_val (p := fun r => r ∈ Iic t)) continuous_const
    · exact h.1.comp continuous_subtype_val.continuousOn (fun _ h => h)
    · exact hc.comp continuous_subtype_val.continuousOn (fun r hr =>
        hU.out hs ht ⟨hr,r.2⟩)
    · intro r hr
      change (r : I) = s at hr
      rw [hr,he]
  refine ⟨d,hc',?_,?_⟩
  · have h0 : (0:I) ≤ s := unitInterval.nonneg s
    simpa [d,h0] using h.2.1
  intro r hr
  change f (d r) = γ r
  by_cases h' : r ≤ s
  · rw [show d r = c r from ite_eq_left h']
    exact h.2.2 h'
  · rw [show d r = k r from ite_eq_right h']
    exact hk (hU.out hs ht ⟨le_of_not_ge h',hr⟩)

theorem lift_by_sections (h0 : f x = γ 0)
    (hsec : ∀ r : I, ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ c, PrefixLift f γ x s c →
      ∃ k : I → X, ContinuousOn k U ∧ EqOn (f ∘ k) γ U ∧ k s = c s) :
    ∃ c : I → X, Continuous c ∧ c 0 = x ∧ f ∘ c = γ := by
  let A : Set I := {t | ∃ c, PrefixLift f γ x t c}
  have hA (r : I) : ∀ᶠ t in 𝓝 r, (r ∈ A ↔ t ∈ A) := by
    obtain ⟨U,hU,hk⟩ := hsec r
    obtain ⟨a,b,hr,hm,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hU
    have step (s t : I) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
        (h : s ∈ A) : t ∈ A := by
      obtain ⟨c,hc⟩ := h
      obtain ⟨k,hk',he,he'⟩ := hk s (hsub hs) c hc
      exact hc.extend hs ht ordConnected_Icc (hk'.mono hsub) (he.mono hsub) he'
    filter_upwards [hm] with t ht
    exact ⟨step r t hr ht,step t r ht hr⟩
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun r hr =>
    (hA r).mono (fun _ h => h.mp hr)
  have hc : IsClosed A := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun r hr =>
    (hA r).mono (fun _ h => mt h.mpr hr))
  have hi : A.Nonempty := by
    refine ⟨0,fun _ => x,continuousOn_const,rfl,?_⟩
    intro t ht
    have he : t = 0 := le_antisymm ht (unitInterval.nonneg t)
    subst t
    exact h0
  obtain ⟨c,hc'⟩ := (show (1:I) ∈ A by rw [IsClopen.eq_univ ⟨hc,ho⟩ hi]; exact mem_univ _)
  have hh : Iic (1:I) = univ := eq_univ_of_forall (fun r => unitInterval.le_one r)
  obtain ⟨hc'',he,he'⟩ := hc'
  rw [hh,continuousOn_univ] at hc''
  rw [hh,eqOn_univ] at he'
  exact ⟨c,hc'',he,he'⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Topology unitInterval
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} {γ : I → Y} {x : X} {s t : I}

/-- Continuation by compact containment of the endpoints of all partial
lifts. No compactness of the whole covering space is assumed. -/
theorem lift_compact [T2Space Y] (hf : IsLocalHomeomorph f)
    (hγ : Continuous γ) (h0 : f x = γ 0)
    {K : Set X} (hK : IsCompact K)
    (hb : ∀ s c, PrefixLift f γ x s c → c s ∈ K) :
    ∃ c : I → X, Continuous c ∧ c 0 = x ∧ f ∘ c = γ := by
  classical
  apply lift_by_sections h0
  intro t
  have aux (y : X) : ∃ U ∈ 𝓝 t, ∃ V ∈ 𝓝 y,
      ∀ s ∈ U, ∀ z ∈ V, f z = γ s →
        ∃ k : I → X, ContinuousOn k U ∧ EqOn (f ∘ k) γ U ∧ k s = z := by
    by_cases hy : f y = γ t
    · obtain ⟨e,he,rfl⟩ := hf y
      refine ⟨γ ⁻¹' e.target,(e.open_target.preimage hγ).mem_nhds ?_,
        e.source,e.open_source.mem_nhds he,?_⟩
      · exact (show γ t ∈ e.target by rw [← hy]; exact e.map_source he)
      intro s hs z hz h
      refine ⟨e.symm ∘ γ,e.symm.continuousOn.comp hγ.continuousOn (fun _ h => h),?_,?_⟩
      · exact fun _ h => e.right_inv h
      · rw [Function.comp_apply,← h,e.left_inv hz]
    · have hc := isClosed_eq (hf.continuous.comp (continuous_snd (X := I)))
        (hγ.comp continuous_fst)
      obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp
        (hc.isOpen_compl.mem_nhds (x := (t,y)) hy)
      exact ⟨U,hU,V,hV,fun s hs z hz h' => (h (a := (s,z)) ⟨hs,hz⟩ h').elim⟩
  choose U hU V hV H using aux
  obtain ⟨S,_,hs⟩ := hK.elim_nhds_subcover V (fun z _ => hV z)
  let W := {s | ∀ y ∈ S, s ∈ U y}
  have hW : W ∈ 𝓝 t := (eventually_all_finset S).mpr (fun y _ => hU y)
  refine ⟨W,hW,?_⟩
  intro s hs' c hc
  obtain ⟨z,hz,hv⟩ := mem_iUnion₂.mp (hs (hb _ _ hc))
  obtain ⟨k,hk,he,he'⟩ := H z s (hs' z hz) (c s) hv (hc.2.2 self_mem_Iic)
  have hsub : W ⊆ U z := fun _ h => h z hz
  exact ⟨k,hk.mono hsub,he.mono hsub,he'⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Topology unitInterval
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} {γ : I → Y} {x : X} {s t : I}

/-- Paths from each basepoint in the same neighbourhood, varying
continuously with the target point. Their individual lifts need no a
priori regularity in that parameter. -/
def RadialLifts (f : X → Y) : Prop :=
  ∀ y : Y, ∃ U ∈ 𝓝 y, ∀ x : X, ∀ hx : f x ∈ U,
    ∃ R : I × U → Y, Continuous R ∧ (∀ z, R (1,z) = z.1) ∧
      (∀ t : I, R (t,⟨f x,hx⟩) = f x) ∧
      ∀ z : U, ∃ c : I → X, Continuous c ∧ c 0 = x ∧
        ∀ t : I, f (c t) = R (t,z)

variable [T2Space X]

omit [TopologicalSpace Y] in
lemma sepMap (f : X → Y) : IsSeparatedMap f :=
  fun _ _ _ h => t2_separation h

lemma RadialLifts.lift (hr : RadialLifts f) (hf : IsLocalHomeomorph f)
    (hγ : Continuous γ) (h0 : f x = γ 0) :
    ∃ c : I → X, Continuous c ∧ c 0 = x ∧ f ∘ c = γ := by
  classical
  apply lift_by_sections h0
  intro r
  obtain ⟨U,hU,h⟩ := hr (γ r)
  let D := γ ⁻¹' U
  refine ⟨D,hγ.continuousAt.preimage_mem_nhds hU,?_⟩
  intro s hs c hc
  have he : f (c s) = γ s := hc.2.2 self_mem_Iic
  have hm : f (c s) ∈ U := he.symm ▸ (show γ s ∈ U from hs)
  obtain ⟨R,hR,hend,hconst,hex⟩ := h (c s) hm
  choose C hC hi hcomp using hex
  let F : I × U → X := fun p => C p.2 p.1
  have hF : Continuous F := by
    apply hf.continuous_lift (sepMap f) ⟨R,hR⟩
    · exact funext fun p => hcomp p.2 p.1
    · exact (show Continuous (fun _ : U => c s) from continuous_const).congr
        (fun z => (hi z).symm)
    · exact hC
  let k : I → X := fun t => if ht : γ t ∈ U then F (1,⟨γ t,ht⟩) else c s
  have hk (t : I) (ht : t ∈ D) : k t = C ⟨γ t,ht⟩ 1 := dite_eq_left ht
  refine ⟨k,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hγ' : Continuous (fun t : D => (⟨γ t,t.2⟩ : U)) :=
      (hγ.comp continuous_subtype_val).subtype_mk _
    exact (hF.comp (continuous_const.prodMk hγ')).congr (fun t => (hk t t.2).symm)
  · intro t ht
    rw [Function.comp_apply,hk t ht,hcomp,hend]
  · let z : U := ⟨f (c s),hm⟩
    have hz : (⟨γ s,hs⟩ : U) = z := Subtype.ext he.symm
    rw [hk s hs,hz,← hi z]
    apply (sepMap f).const_of_comp hf.isLocallyInjective (hC z)
    intro t u
    rw [hcomp,hcomp,hconst,hconst]

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Topology unitInterval
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} {γ : I → Y} {x : X} {s t : I}

theorem RadialLifts.bijective [T2Space X] [PathConnectedSpace X]
    [SimplyConnectedSpace Y] (hr : RadialLifts f) (hf : IsLocalHomeomorph f) :
    Function.Bijective f := by
  constructor
  · intro x y hxy
    let q := PathConnectedSpace.somePath x y
    let p : Path (f x) (f x) := {
      toFun := f ∘ q
      continuous_toFun := hf.continuous.comp q.continuous
      source' := by rw [Function.comp_apply,q.source]
      target' := by rw [Function.comp_apply,q.target,hxy] }
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl (f x))
    have aux (t : I) : ∃ d : C(I,X), d 0 = x ∧ ∀ s, f (d s) = H (t,s) := by
      have hc := H.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
      have h0 : f x = H (t,0) := by
        rw [H.eq_fst t (Or.inl rfl)]
        exact p.source.symm
      obtain ⟨d,hd,hz,he⟩ := hr.lift hf (γ := fun s => H (t,s)) hc h0
      exact ⟨⟨d,hd⟩,hz,fun s => congrFun he s⟩
    choose D h0 he using aux
    have ha : D 1 1 = D 0 1 := hf.monodromy_theorem (sepMap f) H D he
      (fun t => (h0 t).trans (h0 0).symm) 1
    have hb : (D 0 : I → X) = q := by
      apply (sepMap f).eq_of_comp_eq hf.isLocallyInjective (D 0).continuous q.continuous
        _ 0 ((h0 0).trans q.source.symm)
      funext s
      change f (D 0 s) = f (q s)
      rw [he,H.apply_zero]
      rfl
    have hc : D 1 1 = x := by
      rw [← h0 1]
      apply (sepMap f).const_of_comp hf.isLocallyInjective (D 1).continuous
      intro t u
      rw [he,he,H.apply_one,H.apply_one]
      rfl
    rw [hb,q.target] at ha
    exact hc.symm.trans ha
  · intro y
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let q := PathConnectedSpace.somePath (f x) y
    obtain ⟨c,_,_,he⟩ := hr.lift hf q.continuous q.source.symm
    exact ⟨c 1,(congrFun he 1).trans q.target⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000

open scoped unitInterval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem affine_lift_bound
    {Y : Type*} {f : E → Y} {γ : I → Y} {x : E} {s : I}
    {c : I → E} (hc : PrefixLift f γ x s c) (a : Y → E)
    {u v : E} (ha : ∀ t : I, a (γ t) = u + (t:ℝ) • v)
    {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ t : I, ∀ y, f y = γ t →
      ContDiffAt ℝ ∞ (a ∘ f) y ∧
      (∀ w, fderiv ℝ (a ∘ f) y w = 0 → w = 0) ∧
      (∀ w, fderiv ℝ (a ∘ f) y w = v → ‖w‖ ≤ K)) :
    dist (c s) x ≤ K := by
  let L : ℝ → E := fun r => u + r • v
  let D := Icc 0 (s:ℝ)
  let j := projIcc (0:ℝ) 1 zero_le_one
  have hj : MapsTo j D (Iic s) := by
    intro t ht
    dsimp [j]
    rw [projIcc_of_mem _ (show t ∈ I from ⟨ht.1,ht.2.trans s.2.2⟩)]
    exact ht.2
  let z := c ∘ j
  let A := a ∘ f
  have hz : ContinuousOn z D := hc.1.comp continuous_projIcc.continuousOn hj
  have he (t : ℝ) (ht : t ∈ D) : A (z t) = L t := by
    change a ((f ∘ c) (j t)) = _
    rw [hc.2.2 (hj ht),ha]
    dsimp [j]
    rw [projIcc_of_mem _ (show t ∈ I from ⟨ht.1,ht.2.trans s.2.2⟩)]
  have hδ (t : ℝ) (ht : t ∈ D) : ∃ w, HasDerivWithinAt z w D t ∧ ‖w‖ ≤ K := by
    obtain ⟨hA,hker,hb⟩ := hd (j t) (z t) (hc.2.2 (hj ht))
    obtain ⟨e,he',hs,hsm⟩ := GeodesicallyComplete.local_inverse hA hker
    have hL : HasDerivAt L v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add u)
    have hm : L t ∈ e.target := by
      rw [← he t ht,show A = e from he'.symm]
      exact e.map_source hs
    have hsm' : DifferentiableAt ℝ e.symm (L t) := by
      rw [← he t ht]
      exact hsm.differentiableAt (by simp)
    let w := fderiv ℝ e.symm (L t) v
    have hw : HasDerivAt (e.symm ∘ L) w t :=
      hsm'.hasFDerivAt.comp_hasDerivAt _ hL
    have hinv : z =ᶠ[𝓝[D] t] e.symm ∘ L := by
      filter_upwards [self_mem_nhdsWithin,
        (hz t ht).preimage_mem_nhdsWithin (e.open_source.mem_nhds hs)] with r hr hr'
      rw [Function.comp_apply,← he r hr, show A = e from he'.symm, e.left_inv hr']
    have hinv' := hinv.eq_of_nhdsWithin ht
    refine ⟨w,hw.hasDerivWithinAt.congr_of_eventuallyEq hinv hinv',hb _ ?_⟩
    have hu : HasDerivAt (A ∘ e.symm ∘ L) (fderiv ℝ A (z t) w) t := by
      rw [hinv']
      apply HasFDerivAt.comp_hasDerivAt _ _ hw
      rw [← hinv']
      exact (hA.differentiableAt (by simp)).hasFDerivAt
    apply hu.unique
    apply hL.congr_of_eventuallyEq
    filter_upwards [hL.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hm)] with r hr
    rw [Function.comp_apply,Function.comp_apply,show A = e from he'.symm,e.right_inv hr]
  choose! w hw hb using hδ
  have hp := norm_image_sub_le_of_norm_deriv_le_segment' hw
    (fun r hr => hb r (Ico_subset_Icc_self hr)) (s:ℝ) (right_mem_Icc.mpr s.2.1)
  have h1 : z s = c s := by
    rw [show z = c ∘ j from rfl, Function.comp_apply]
    exact congrArg c (projIcc_of_mem zero_le_one s.2)
  have h0 : z 0 = x := by
    change c (projIcc 0 1 zero_le_one 0) = x
    rw [projIcc_of_mem _ (left_mem_Icc.mpr zero_le_one)]
    exact hc.2.1
  rw [h1,h0,sub_zero] at hp
  rw [dist_eq_norm]
  exact hp.trans (mul_le_of_le_one_right hK s.2.2)

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000

open scoped unitInterval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma quadratic_coercive {G : E →L[ℝ] E →L[ℝ] ℝ} (hp : ∀ u, u ≠ 0 → 0 < G u u) :
    ∃ m : ℝ, 0 < m ∧ ∀ w : E, ‖w‖ ^ 2 * m ≤ G w w := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := Metric.sphere (0:E) 1
  by_cases h : S.Nonempty
  · have hc : Continuous (fun w : E => G w w) :=
      G.continuous.clm_apply continuous_id
    obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn h hc.continuousOn
    have hz' : z ≠ 0 := by
      intro he
      simp [he] at hz
    refine ⟨G z z,hp z hz',?_⟩
    intro w
    by_cases hw : w = 0
    · simp [hw]
    have hu : ‖w‖⁻¹ • w ∈ S := by
      rw [show S = Metric.sphere (0:E) 1 from rfl,Metric.mem_sphere,dist_zero_right]
      simpa using (norm_smul_inv_norm (𝕜 := ℝ) hw)
    have hle : G z z ≤ G (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := hm hu
    have hh := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖w‖)
    apply hh.trans_eq
    have hn := norm_ne_zero_iff.mpr hw
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    field_simp
  · refine ⟨1,zero_lt_one,?_⟩
    intro w
    by_cases hw : w = 0
    · simp [hw]
    exfalso
    apply h
    refine ⟨‖w‖⁻¹ • w,?_⟩
    rw [show S = Metric.sphere (0:E) 1 from rfl,Metric.mem_sphere,dist_zero_right]
    simpa using (norm_smul_inv_norm (𝕜 := ℝ) hw)

lemma quadratic_uniform_bound {G : E →L[ℝ] E →L[ℝ] ℝ} (hp : ∀ u, u ≠ 0 → 0 < G u u)
    {A : I → ℝ} (hA : Continuous A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t w, G w w ≤ A t → ‖w‖ ≤ K := by
  obtain ⟨m,hm,hb⟩ := quadratic_coercive hp
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hA.continuousOn
  refine ⟨Real.sqrt (A t / m), Real.sqrt_nonneg _,?_⟩
  intro s w hw
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hm).mpr ((hb w).trans (hw.trans (ht (mem_univ s)))))

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard

set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete


open scoped unitInterval
variable (C : GeodesicallyComplete g) (h : NPC g) (p : M)
include h

lemma lift_line {γ : I → M} {x : E} (hγ : Continuous γ) (h0 : C.exp p x = γ 0)
    (a : M) (hchart : ∀ t : I, γ t ∈ (chartAt E a).source)
    {u v : E} (ha : ∀ t : I, chartAt E a (γ t) = u + (t:ℝ) • v) :
    ∃ c : I → E, Continuous c ∧ c 0 = x ∧ C.exp p ∘ c = γ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let G : I → E →L[ℝ] E →L[ℝ] ℝ :=
    fun t => metricInChart g a (chartAt E a (γ t))
  have hG : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (h.smooth a _ (hchart t)).continuousAt.comp (f := chartAt E a ∘ γ)
      (((chartAt E a).continuousAt (hchart t)).comp hγ.continuousAt)
  have hA : Continuous (fun t => G t v v) :=
    (hG.clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨K,hK,hb⟩ := quadratic_uniform_bound (h.pos p) hA
  apply lift_compact (C.local_exp h p) hγ h0 (isCompact_closedBall x K)
  intro s c hc
  apply affine_lift_bound hc (chartAt E a) ha hK
  intro t y hy
  have hm : C.exp p y ∈ (chartAt E a).source := by rw [hy]; exact hchart t
  refine ⟨C.exp_coord_smooth h p hm,C.exp_kernel h p hm,?_⟩
  intro w hw
  have he := C.exp_expands h p hm w
  apply hb t w
  simpa only [hw,hy] using he

theorem radial_lifts : RadialLifts (C.exp p) := by
  intro y
  let e := chartAt E y
  have hy : y ∈ e.source := mem_chart_source E y
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source hy))
  let B := Metric.ball (e y) r
  let U := e.source ∩ e ⁻¹' B
  have hU : U ∈ 𝓝 y :=
    inter_mem (e.open_source.mem_nhds hy)
      ((e.continuousAt hy).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  refine ⟨U,hU,?_⟩
  intro x hx
  let u := e (C.exp p x)
  let L : I × U → E := fun a => u + (a.1:ℝ) • (e a.2.1 - u)
  let R : I × U → M := e.symm ∘ L
  have hL (a : I × U) : L a ∈ e.target := by
    apply hr'
    have hc := convex_ball (e y) r
    exact hc.add_smul_sub_mem hx.2 a.2.2.2 a.1.2
  have hR : Continuous R := by
    have he : Continuous (fun a : I × U => e a.2.1) :=
      e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_snd)
        (fun a => a.2.2.1)
    have hl : Continuous L := continuous_const.add
      ((continuous_subtype_val.comp continuous_fst).smul (he.sub continuous_const))
    exact e.symm.continuousOn.comp_continuous hl hL
  refine ⟨R,hR,?_,?_,?_⟩
  · intro z
    simp [R,L,e.left_inv z.2.1]
  · intro t
    simp [R,L,u,e.left_inv hx.1]
  intro z
  have hr0 : C.exp p x = R (0,z) := by simp [R,L,u,e.left_inv hx.1]
  have hr' : Continuous (fun t : I => R (t,z)) :=
    hR.comp (continuous_id.prodMk continuous_const)
  obtain ⟨c,hc,hinit,hf⟩ := C.lift_line h p hr' hr0 y
    (fun t => e.map_target (hL (t,z))) (u := u) (v := e z.1 - u)
    (fun t => e.right_inv (hL (t,z)))
  exact ⟨c,hc,hinit,fun t => congrFun hf t⟩

/-- Global Cartan–Hadamard conclusion for the time-one exponential. -/
theorem exp_bijective [SimplyConnectedSpace M] : Function.Bijective (C.exp p) :=
  (C.radial_lifts h p).bijective (C.local_exp h p)

end GeodesicallyComplete

end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end
