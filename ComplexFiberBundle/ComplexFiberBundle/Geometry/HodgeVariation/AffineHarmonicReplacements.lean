import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
open Filter Topology
open scoped ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {A B : X → ℂ}


theorem reMaximum {u : X → ℝ} {x : X} (hm : ∀ y, u y ≤ u x)
    (h : ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ x x) ∧
        ∀ᶠ y in 𝓝 x, u y = (f (chartAt ℂ x y)).re) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  obtain ⟨f,hf,hu⟩ := h
  let e := chartAt ℂ x
  have hs : x ∈ e.source := mem_chart_source ℂ x
  obtain hc|ho := hf.eventually_constant_or_nhds_le_map_nhds
  · filter_upwards [hu,(e.continuousAt hs).eventually hc] with y hy h
    rw [hy,hu.self_of_nhds,h]
  · have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hs] using (e.continuousAt_symm (e.map_source hs)).tendsto
    have hle : ∀ᶠ w in 𝓝 (f (e x)), w.re ≤ (f (e x)).re := by
      apply Filter.Eventually.filter_mono ho
      rw [eventually_map]
      filter_upwards [he.eventually hu,e.open_target.mem_nhds (e.map_source hs)] with w h hz
      change u (e.symm w) = (f (e (e.symm w))).re at h
      rw [e.right_inv hz] at h
      rw [← h, ← hu.self_of_nhds]
      exact hm _
    let q := fun t : ℝ => f (e x) + t
    have hq : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (f (e x))) := by
      have hc : Continuous q := continuous_const.add Complex.continuous_ofReal
      simpa [q] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨t,ht,ht0⟩ := ((hq.eventually hle).and
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
    simp [q,ht0.not_ge] at ht

variable {n : ℕ}

theorem cycleValues (D : Fin n → Set X) (u : ℕ → X → ℝ)
    (hend : u n = u 0) (hout : ∀ (i : Fin n) x, x ∉ D i → u (i.val+1) x = u i.val x)
    (x : X) (hx : ∃ i, x ∈ D i) (k : ℕ) (hk : k ≤ n) :
    ∃ i : Fin n, x ∈ D i ∧ u (i.val+1) x = u k x := by
  by_contra! hh
  have advance (l : ℕ) (hl : l ≤ n) (h : u l x = u k x) :
      u 0 x = u k x ∧ ∀ i : Fin n, i.val < l → x ∉ D i := by
    induction l with
    | zero => exact ⟨h,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ l ih =>
      let j : Fin n := ⟨l,hl⟩
      have hn : x ∉ D j := fun h' => hh j h' h
      obtain ⟨h0,h1⟩ := ih (by omega) ((hout j x hn).symm.trans h)
      refine ⟨h0, fun i hi => ?_⟩
      by_cases he : i.val = l
      · exact (show i = j from Fin.ext he).symm ▸ hn
      · exact h1 _ (by omega)
  have h0 := (advance k hk rfl).1
  obtain ⟨i,hi⟩ := hx
  exact (advance n le_rfl (by rw [hend,h0])).2 i i.isLt hi

/-- A cycle of harmonic replacements with zero net change is stationary.
It is enough to compare the updated functions where their disks meet:
their difference is locally a real part. This also covers affine local
potentials with locally constant differences on overlaps. -/
theorem stationaryCycle [CompactSpace X] [ConnectedSpace X]
    (D : Fin n → Set X) (u : ℕ → X → ℝ) (cu : ∀ i, Continuous (u i))
    (hcov : ∀ x, ∃ i, x ∈ D i) (hp : ∃ x i, ∀ j, x ∈ D j → j = i)
    (hend : u n = u 0) (hout : ∀ (i : Fin n) x, x ∉ D i → u (i.val+1) x = u i.val x)
    (hd : ∀ (i j : Fin n) x, x ∈ D i → x ∈ D j →
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ x x) ∧
        ∀ᶠ y in 𝓝 x, u (i.val+1) y - u (j.val+1) y = (f (chartAt ℂ x y)).re) :
    ∀ i ≤ n, u i = u 0 := by
  let T := Fin (n+1)
  let Δ := fun i j : T => fun x => u i.val x - u j.val x
  let W := fun p : T × T × X => Δ p.1 p.2.1 p.2.2
  have cW : Continuous W := by
    have cc : Continuous (fun i : T => (⟨u i.val,cu _⟩ : C(X,ℝ))) := continuous_of_discreteTopology
    exact ((cc.comp continuous_fst).eval (continuous_snd.comp continuous_snd)).sub
      ((cc.comp (continuous_fst.comp continuous_snd)).eval (continuous_snd.comp continuous_snd))
  obtain ⟨⟨i,j,y⟩,_,hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cW.continuousOn
  let M := Δ i j y
  have upper (a b : T) (x : X) : Δ a b x ≤ M := hmax (Set.mem_univ (a,b,x))
  let Z := ⋃ a : T, ⋃ b : T, {x : X | Δ a b x = M}
  have hZ (x : X) : x ∈ Z ↔ ∃ a b : T, Δ a b x = M := by simp [Z]
  have attain (x : X) (a : T) := cycleValues D u hend hout x (hcov x) a.val (by omega)
  have cz : IsClosed Z := isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite
    fun b => isClosed_eq ((cu _).sub (cu _)) continuous_const
  have oz : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨a,b,hab⟩ := (hZ x).mp hx
    obtain ⟨i,hi,ei⟩ := attain x a
    obtain ⟨j,hj,ej⟩ := attain x b
    have he : Δ i.succ j.succ x = M := by
      change u (i.val+1) x - u (j.val+1) x = M
      rw [ei,ej]; exact hab
    have hm : ∀ z, Δ i.succ j.succ z ≤ Δ i.succ j.succ x := fun z => by
      rw [he]; exact upper _ _ _
    filter_upwards [reMaximum hm (hd i j x hi hj)] with z hz
    exact (hZ z).mpr ⟨i.succ,j.succ,hz.trans he⟩
  have all : Z = Set.univ := (show IsClopen Z from ⟨cz,oz⟩).eq_univ
    ⟨y,(hZ y).mpr ⟨i,j,rfl⟩⟩
  obtain ⟨x,k,hk⟩ := hp
  obtain ⟨a,b,hab⟩ := (hZ x).mp (by rw [all]; trivial)
  obtain ⟨s,hs,es⟩ := attain x a
  obtain ⟨t,ht,et⟩ := attain x b
  have hst : s = t := (hk s hs).trans (hk t ht).symm
  have hm : M = 0 := by
    rw [← hab]
    dsimp only [Δ]
    rw [← es,← et,hst,sub_self]
  intro r hr
  funext z
  let v : T := ⟨r,by omega⟩
  have le (a b : T) : u a.val z ≤ u b.val z := sub_nonpos.mp ((upper a b z).trans_eq hm)
  exact le_antisymm (le v 0) (le 0 v)

open scoped NNReal
variable [CompactSpace X]

theorem positiveBound {A : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)}
    (hp : ∀ v, 0 ≤ v → 0 ≤ A v) {q : ℝ} (hq : 0 ≤ q) (hA : A 1 = q • (1:C(X,ℝ)))
    (v : C(X,ℝ)) : ‖A v‖ ≤ q * ‖v‖ := by
  have upper (w : C(X,ℝ)) (x : X) : A w x ≤ q * ‖w‖ := by
    have h : 0 ≤ ‖w‖ • (1:C(X,ℝ)) - w := by
      intro y
      change (0:ℝ) ≤ ‖w‖ * 1 - w y
      rw [sub_nonneg]
      simpa using (le_abs_self (w y)).trans (w.norm_coe_le_norm y)
    have he := hp _ h
    rw [map_sub,map_smul,hA] at he
    have he' := he x
    change (0:ℝ) ≤ ‖w‖ * (q*1) - A w x at he'
    rw [sub_nonneg] at he'
    simpa [mul_comm] using he'
  apply ((A v).norm_le (mul_nonneg hq (norm_nonneg _))).mpr
  intro x
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨?_, upper v x⟩
  have h := upper (-v) x
  rw [map_neg, ContinuousMap.neg_apply, norm_neg] at h
  exact neg_le.mp h

/-- Positive probability kernels sharing a common lower bound admit a
linear solution operator up to one real constant. This argument takes
place on continuous functions themselves, without a quotient norm. -/
theorem solveUpToConstant (A : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (L : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hA : A 1 = 1) (hL : L 1 = 1)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : ∀ v : C(X,ℝ), 0 ≤ v → ∀ x, c * L v ≤ A v x) :
    ∃ (S : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (d : C(X,ℝ) →ₗ[ℝ] ℝ),
      ∀ f, A (S f) + f = S f + d f • (1:C(X,ℝ)) := by
  let B := A - (c • L).smulRight (1:C(X,ℝ))
  have hb : ∀ v, 0 ≤ v → 0 ≤ B v := by
    intro v hv
    unfold B
    intro x
    change (0:ℝ) ≤ A v x - c * L v * 1
    rw [sub_nonneg]
    simpa using hp v hv x
  have hB : B 1 = (1-c) • (1:C(X,ℝ)) := by
    unfold B
    rw [LinearMap.sub_apply,LinearMap.smulRight_apply,hA,LinearMap.smul_apply,hL,
      smul_eq_mul,mul_one,sub_smul,one_smul]
  let q : ℝ≥0 := ⟨1-c, sub_nonneg.mpr hc1⟩
  have hcontr (f : C(X,ℝ)) : ContractingWith q (fun v => B v + f) := by
    constructor
    · change 1 - c < (1:ℝ)
      exact sub_lt_self _ hc
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_add_right,dist_eq_norm,dist_eq_norm,← map_sub]
    exact positiveBound hb q.property hB _
  let T := LinearMap.id - B
  have ht (u f : C(X,ℝ)) : T u = f ↔ Function.IsFixedPt (fun v => B v + f) u := by
    change u - B u = f ↔ B u + f = u
    rw [sub_eq_iff_eq_add',eq_comm]
  have hbij : Function.Bijective T := by
    constructor
    · intro v w h
      exact (hcontr (T w)).fixedPoint_unique' ((ht _ _).mp h) ((ht _ _).mp rfl)
    · intro f
      exact ⟨_, (ht _ _).mpr (hcontr f).fixedPoint_isFixedPt⟩
  let S := (LinearEquiv.ofBijective T hbij).symm.toLinearMap
  refine ⟨S,(c • L).comp S,?_⟩
  intro f
  have h : T (S f) = f := (LinearEquiv.ofBijective T hbij).apply_symm_apply f
  have e := (ht _ _).mp h
  change A (S f) - (c • L) (S f) • (1:C(X,ℝ)) + f = S f at e
  rw [sub_add_eq_add_sub,sub_eq_iff_eq_add] at e
  exact e

abbrev Kernel (X : Type*) [TopologicalSpace X] := C(X,ℝ) →ₗ[ℝ] C(X,ℝ)

def roundMap (R : ℕ → Kernel X) : ℕ → Kernel X
  | 0 => LinearMap.id
  | i+1 => (R i).comp (roundMap R i)

/-- A connected sequence of positive replacements propagates the
first disk's lower bound to a uniform lower bound on the whole space. -/
theorem propagateLower [ConnectedSpace X] {n : ℕ} (D : ℕ → Set X)
    (R : ℕ → Kernel X) (L : C(X,ℝ) →ₗ[ℝ] ℝ) (hL : L 1 = 1)
    (hL₀ : ∀ v, 0 ≤ v → 0 ≤ L v) (b : C(X,ℝ)) (hb : 0 ≤ b)
    (hD : ∀ x ∈ D 0, 0 < b x)
    (hstart : ∀ v, 0 ≤ v → L v • b ≤ R 0 v)
    (hcover : ∀ x, ∃ i ≤ n, x ∈ D i)
    (hoverlap : ∀ k < n, ∃ i ≤ k, ∃ x ∈ D i, x ∈ frontier (D (k+1)))
    (hunit : ∀ i ≤ n, R i 1 = 1) (hmono : ∀ i ≤ n, Monotone (R i))
    (hout : ∀ i ≤ n, ∀ x ∉ D i, ∀ v, R i v x = v x)
    (hpos : ∀ i ≤ n, ∀ v, 0 ≤ v → ∀ x ∈ frontier (D i), 0 < v x →
      ∀ y ∈ D i, 0 < R i v y) :
    roundMap R (n+1) 1 = 1 ∧
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ v, 0 ≤ v → ∀ x, c * L v ≤ roundMap R (n+1) v x := by
  have prop (k : ℕ) (hk : k ≤ n) :
      roundMap R (k+1) 1 = 1 ∧ ∃ w : C(X,ℝ), 0 ≤ w ∧
      (∀ v, 0 ≤ v → L v • w ≤ roundMap R (k+1) v) ∧
      ∀ i ≤ k, ∀ y ∈ D i, 0 < w y := by
    induction k with
    | zero =>
      refine ⟨hunit 0 hk,b,hb,hstart,?_⟩
      intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
      exact hD
    | succ k ih =>
      obtain ⟨h1,w,hw,hw₁,hw₂⟩ := ih (by omega)
      obtain ⟨i,hi,x,hx,hx'⟩ := hoverlap k hk
      refine ⟨?_,R (k+1) w,?_,?_,?_⟩
      · rw [roundMap,LinearMap.comp_apply,h1,hunit _ hk]
      · simpa only [map_zero] using (hmono (k+1) hk hw)
      · intro v hv
        have h := hmono (k+1) hk (hw₁ v hv)
        rw [map_smul] at h
        exact h
      · intro j hj y hy
        by_cases he : y ∈ D (k+1)
        · exact hpos _ hk w hw x hx' (hw₂ i hi x hx) y he
        · have ne : j ≠ k+1 := by intro e; exact he (e ▸ hy)
          rw [hout _ hk y he]
          exact hw₂ j (by omega) y hy
  obtain ⟨h1,w,hw,hw₁,hw₂⟩ := prop n le_rfl
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty w.continuous.continuousOn
  obtain ⟨i,hi,hx⟩ := hcover x
  refine ⟨h1,w x,hw₂ i hi x hx,?_,?_⟩
  · have h := hw₁ 1 (fun _ => zero_le_one)
    rw [h1,hL,one_smul] at h
    exact h x
  · intro v hv y
    calc
      w x * L v ≤ w y * L v := mul_le_mul_of_nonneg_right (hm (Set.mem_univ _)) (hL₀ _ hv)
      _ = L v * w y := mul_comm _ _
      _ ≤ _ := hw₁ _ hv y

def replaceSteps (R : ℕ → Kernel X) (b : ℕ → C(X,ℝ)) (v : C(X,ℝ)) : ℕ → C(X,ℝ)
  | 0 => v
  | i+1 => R i (replaceSteps R b v i) + b i

theorem replaceFormula (R : ℕ → Kernel X) (b : ℕ → C(X,ℝ)) (v : C(X,ℝ)) (i : ℕ) :
    replaceSteps R b v i = roundMap R i v + replaceSteps R b 0 i := by
  induction i with
  | zero => simp [replaceSteps,roundMap]
  | succ i ih =>
    simp only [replaceSteps,ih,map_add,add_assoc,roundMap,LinearMap.comp_apply]

/-- Li–Sheng, proof of Theorem 6.32, line 2851. For a finite sequence of
affine local replacements, solve all simultaneous equations whenever a
single real linear obstruction vanishes. The hypotheses here are pointwise
properties of the individual replacements and of the cover. -/
theorem simultaneousReplacements [ConnectedSpace X] {n : ℕ} (D : ℕ → Set X)
    (R : ℕ → Kernel X) (L : C(X,ℝ) →ₗ[ℝ] ℝ) (hL : L 1 = 1)
    (hL₀ : ∀ v, 0 ≤ v → 0 ≤ L v) (w : C(X,ℝ)) (hw : 0 ≤ w)
    (hD : ∀ x ∈ D 0, 0 < w x)
    (hstart : ∀ v, 0 ≤ v → L v • w ≤ R 0 v)
    (hcover : ∀ x, ∃ i ≤ n, x ∈ D i)
    (hprivate : ∃ x i, ∀ j ≤ n, x ∈ D j → j = i)
    (hoverlap : ∀ k < n, ∃ i ≤ k, ∃ x ∈ D i, x ∈ frontier (D (k+1)))
    (hunit : ∀ i ≤ n, R i 1 = 1) (hmono : ∀ i ≤ n, Monotone (R i))
    (hout : ∀ i ≤ n, ∀ x ∉ D i, ∀ v, R i v x = v x)
    (hpos : ∀ i ≤ n, ∀ v, 0 ≤ v → ∀ x ∈ frontier (D i), 0 < v x →
      ∀ y ∈ D i, 0 < R i v y) :
    ∃ (S : Kernel X) (d : C(X,ℝ) →ₗ[ℝ] ℝ),
    ∀ b : ℕ → C(X,ℝ), (∀ i ≤ n, ∀ x ∉ D i, b i x = 0) →
      (∀ i ≤ n, ∀ j ≤ n, ∀ x ∈ D i, x ∈ D j → ∀ v u,
        ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ x x) ∧ ∀ᶠ y in 𝓝 x,
          (R i v + b i) y - (R j u + b j) y = (f (chartAt ℂ x y)).re) →
      let g := replaceSteps R b 0 (n+1)
      d g = 0 → ∀ i ≤ n, R i (S g) + b i = S g := by
  obtain ⟨h1,c,hc,hc1,h⟩ := propagateLower D R L hL hL₀ w hw hD hstart hcover
    hoverlap hunit hmono hout hpos
  obtain ⟨S,d,hsol⟩ := solveUpToConstant _ _ h1 hL hc hc1 h
  refine ⟨S,d,?_⟩
  intro b hb hd g hg
  let u := replaceSteps R b (S g)
  let E : Fin (n+1) → Set X := fun i => D i.val
  have hcy : u (n+1) = u 0 := by
    have e := hsol g
    rw [hg,zero_smul, add_zero] at e
    exact (replaceFormula R b (S g) (n+1)).trans e
  have hcov (x : X) : ∃ i, x ∈ E i := by
    obtain ⟨i,hi,hx⟩ := hcover x
    exact ⟨⟨i,Nat.lt_succ_iff.mpr hi⟩,hx⟩
  have hp : ∃ x i, ∀ j, x ∈ E j → j = i := by
    obtain ⟨x,k,hk⟩ := hprivate
    obtain ⟨i,hi⟩ := hcov x
    exact ⟨x,i,fun j hj => Fin.ext ((hk _ (Nat.lt_succ_iff.mp j.isLt) hj).trans (hk _ (Nat.lt_succ_iff.mp i.isLt) hi).symm)⟩
  have hstay (i : Fin (n+1)) (x) (hx : x ∉ E i) :
      u (i.val+1) x = u i.val x := by
    change (R i.val (u i.val) + b i.val) x = _
    rw [ContinuousMap.add_apply,hout _ (Nat.lt_succ_iff.mp i.isLt) x hx,hb _ (Nat.lt_succ_iff.mp i.isLt) x hx,add_zero]
  have hs : ∀ i ≤ n+1, u i = u 0 := by
    intro k hk
    apply ContinuousMap.ext
    intro y
    exact congrFun (stationaryCycle E (fun i => u i) (fun i => (u i).continuous)
      hcov hp (congrArg DFunLike.coe hcy) hstay
      (fun i j x hi hj => hd _ (Nat.lt_succ_iff.mp i.isLt) _ (Nat.lt_succ_iff.mp j.isLt) x hi hj (u i.val) (u j.val)) k hk) y
  intro i hi
  change R i (u 0) + b i = u 0
  rw [← hs i (by omega)]
  exact (hs (i+1) (by omega)).trans (hs i (by omega)).symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
