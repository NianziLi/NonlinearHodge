import ComplexFiberBundle.Geometry.WeilCriterion.CurveScalarStokes
import ComplexFiberBundle.Geometry.WeilCriterion.CauchyPoleKernel
import ComplexFiberBundle.Geometry.WeilCriterion.PushDensity
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Trace duality, endomorphism pushforwards, and Cauchy-pole overlap exactness -/

noncomputable section

open TopologicalSpace Topology Set Filter MeasureTheory
open scoped Manifold ContDiff Classical
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.CauchyTransform

namespace ComplexFiberBundle.Cohomology.SerreDuality

section TraceDuality

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

local notation "EndV" => V →L[ℂ] V

private def elemOp (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (i j : Fin (Module.finrank ℂ V)) : EndV :=
  (b.coord j).toContinuousLinearMap.smulRight (b i)

private lemma elemOp_apply (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (i j : Fin (Module.finrank ℂ V)) (w : V) :
    elemOp b i j w = b.repr w j • b i := rfl

private lemma elemOp_basis (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (i j k : Fin (Module.finrank ℂ V)) :
    elemOp b i j (b k) = if j = k then b i else 0 := by
  by_cases h : j = k
  · subst h; simp [elemOp_apply, b.repr_self]
  · simp [elemOp_apply, b.repr_self, h]

private lemma comp_elemOp_basis (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (M : EndV) (j i k : Fin (Module.finrank ℂ V)) :
    (M.comp (elemOp b j i)) (b k) = if i = k then M (b j) else 0 := by
  simp only [ContinuousLinearMap.comp_apply, elemOp_basis]
  split_ifs <;> simp

private lemma trace_comp_elemOp (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (M : EndV) (i j : Fin (Module.finrank ℂ V)) :
    LinearMap.trace ℂ V (M.comp (elemOp b j i)).toLinearMap = b.repr (M (b j)) i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, comp_elemOp_basis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

def traceEquiv : EndV ≃L[ℂ] (EndV →L[ℂ] ℂ) := by
  let b := Module.finBasis ℂ V
  let toFun : EndV →ₗ[ℂ] (EndV →L[ℂ] ℂ) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap
        { toFun := fun N => LinearMap.trace ℂ V (M.comp N).toLinearMap
          map_add' := fun N₁ N₂ => by simp [ContinuousLinearMap.comp_add]
          map_smul' := fun c N => by simp }
      map_add' := fun M₁ M₂ => by ext N; simp [ContinuousLinearMap.add_comp]
      map_smul' := fun c M => by ext N; simp }
  let invFun : (EndV →L[ℂ] ℂ) →ₗ[ℂ] EndV :=
    { toFun := fun φ => ∑ i, ∑ j, φ (elemOp b j i) • elemOp b i j
      map_add' := fun φ₁ φ₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c φ => by simp [smul_smul, Finset.smul_sum] }
  have expand (M : EndV) : M = ∑ i, ∑ j, (toFun M) (elemOp b j i) • elemOp b i j := by
    ext w
    rw [← b.sum_repr w]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, elemOp_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg ((b.repr w k) • ·)
    calc M (b k) = ∑ i, b.repr (M (b k)) i • b i := (b.sum_repr (M (b k))).symm
      _ = ∑ i, ∑ j, (if k = j then (toFun M) (elemOp b j i) • (b.repr (b k) j • b i) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte, b.repr_self, Finsupp.single_eq_same, one_smul]
            congr 1
            change b.repr (M (b k)) i = LinearMap.trace ℂ V (M.comp (elemOp b k i)).toLinearMap
            exact (trace_comp_elemOp b M i k).symm
          · intro j _ hj; simp [hj.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
      _ = ∑ i, ∑ j, (toFun M) (elemOp b j i) • (b.repr (b k) j • b i) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [b.repr_self, Finsupp.single_apply]
          split_ifs with h
          · rfl
          · simp
  have right_inv : ∀ φ, toFun (invFun φ) = φ := by
    intro φ
    ext N
    have hbasis (a c : Fin (Module.finrank ℂ V)) :
        (toFun (invFun φ)) (elemOp b a c) = φ (elemOp b a c) := by
      change LinearMap.trace ℂ V
        (((ContinuousLinearMap.compL ℂ V V V).flip (elemOp b a c))
          (∑ i, ∑ j, φ (elemOp b j i) • elemOp b i j)).toLinearMap = _
      simp only [map_sum, map_smul, ContinuousLinearMap.toLinearMap_sum,
        ContinuousLinearMap.toLinearMap_smul, smul_eq_mul,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single a]
        · rw [trace_comp_elemOp, elemOp_basis]
          simp [b.repr_self]
        · intro j _ hj
          rw [trace_comp_elemOp, elemOp_basis]
          simp [hj]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [trace_comp_elemOp, elemOp_basis]
        split_ifs <;> simp [b.repr_self, hi]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    conv_lhs => rw [expand N]
    conv_rhs => rw [expand N]
    simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul, hbasis]
  let e : EndV ≃ₗ[ℂ] (EndV →L[ℂ] ℂ) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun M => (expand M).symm
      right_inv := right_inv
      map_add' := toFun.map_add'
      map_smul' := toFun.map_smul' }
  exact { toLinearEquiv := e
          continuous_toFun := LinearMap.continuous_of_finiteDimensional toFun
          continuous_invFun := LinearMap.continuous_of_finiteDimensional invFun }

lemma traceEquiv_apply (M N : EndV) :
    traceEquiv M N = LinearMap.trace ℂ V (M.comp N).toLinearMap := rfl

end TraceDuality

section DensityModules

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "EndV" => V →L[ℂ] V

lemma dbar_zero_fn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] (z v : ℂ) : dbar (fun _ : ℂ => (0 : W)) z v = 0 := by
  simp [dbar, antiPart_apply]

lemma dbar_add_fn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {f g : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    dbar (f + g) z v = dbar f z v + dbar g z v := by
  simp only [dbar, fderiv_add hf hg, antiPart_apply, ContinuousLinearMap.add_apply, smul_add]
  abel

lemma dbar_sub_fn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {f g : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    dbar (f - g) z v = dbar f z v - dbar g z v := by
  simp only [dbar, fderiv_sub hf hg, antiPart_apply, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel

lemma dbar_smul_fn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {f : ℂ → W} {z : ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    dbar (c • f) z v = c • dbar f z v := by
  have h1 := dbar_frame (differentiableAt_const (ContinuousLinearMap.lsmul ℂ ℂ c)) hf v
  change dbar (fun y => (ContinuousLinearMap.lsmul ℂ ℂ c) (f y)) z v = c • dbar f z v
  exact h1

def densitySubmodule : Submodule ℂ (ι → ℂ → EndV) where
  carrier := {a | Density e A a}
  zero_mem' := ⟨fun _ => contDiffOn_const, fun _ _ _ _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩
    refine ⟨fun i => (ha₁ i).add (hb₁ i), fun i j s hi hj => ?_⟩
    simp only [Pi.add_apply, ha₂ i j s hi hj, hb₂ i j s hi hj,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, smul_add]
  smul_mem' := by
    rintro c a ⟨ha₁, ha₂⟩
    refine ⟨fun i => (contDiffOn_const (c := c)).smul (ha₁ i), fun i j s hi hj => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, ha₂ i j s hi hj]
    ext w
    change c • (((J i j s 1 * star (J i j s 1)) • (A.T j i s).comp ((a j (e.chart j s)).comp (A.T i j s))) w) =
      ((J i j s 1 * star (J i j s 1)) • (A.T j i s).comp (((c • a j (e.chart j s))).comp (A.T i j s))) w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_comm c]

def exactSubmodule : Submodule ℂ (densitySubmodule e A) where
  carrier := {y | ExactDensity e A y.1}
  zero_mem' := ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ _ _ _ => by simp,
    fun _ _ _ => dbar_zero_fn _ _⟩
  add_mem' := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ⟨b₁, hb₁s, hb₁t, hb₁d⟩ ⟨b₂, hb₂s, hb₂t, hb₂d⟩
    refine ⟨b₁ + b₂, fun i => (hb₁s i).add (hb₂s i), fun i j s hi hj => ?_, fun i z hz => ?_⟩
    · simp only [Pi.add_apply, hb₁t i j s hi hj, hb₂t i j s hi hj,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, smul_add]
    · have d1 := ((hb₁s i).contDiffAt ((e.chart i).open_target.mem_nhds hz)).differentiableAt (by simp)
      have d2 := ((hb₂s i).contDiffAt ((e.chart i).open_target.mem_nhds hz)).differentiableAt (by simp)
      change dbar (b₁ i + b₂ i) z 1 = y₁ i z + y₂ i z
      rw [dbar_add_fn d1 d2, hb₁d i z hz, hb₂d i z hz]
  smul_mem' := by
    rintro c ⟨y, hy⟩ ⟨b, hbs, hbt, hbd⟩
    refine ⟨c • b, fun i => (contDiffOn_const (c := c)).smul (hbs i), fun i j s hi hj => ?_, fun i z hz => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, hbt i j s hi hj]
      ext w
      change c • (((J i j s 1) • (A.T j i s).comp ((b j (e.chart j s)).comp (A.T i j s))) w) =
        ((J i j s 1) • (A.T j i s).comp (((c • b j (e.chart j s))).comp (A.T i j s))) w
      simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_comm c]
    · have d := ((hbs i).contDiffAt ((e.chart i).open_target.mem_nhds hz)).differentiableAt (by simp)
      change dbar (c • b i) z 1 = c • y i z
      rw [dbar_smul_fn c d, hbd i z hz]

lemma exact_of_eqOn_target (y : densitySubmodule e A)
    (h : ∀ i z, z ∈ (e.chart i).target → y.1 i z = 0) :
    y ∈ exactSubmodule e A :=
  ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ _ _ _ => by simp,
    fun i z hz => (dbar_zero_fn z 1).trans (h i z hz).symm⟩

end DensityModules

section PushHelpers

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "EndV" => V →L[ℂ] V

def myTransport (i j : ι) (s : S) : EndV →L[ℂ] EndV :=
  let c := ContinuousLinearMap.compL ℂ V V V
  (c (A.T i j s)).comp (c.flip (A.T j i s))

lemma myTransport_refl {s : S} (i : ι) (hi : s ∈ O i) (B : EndV) :
    myTransport A i i s B = B := by
  ext w
  simp [myTransport, A.refl i s hi]

lemma myTransport_cocycle {s : S} (i j k : ι)
    (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) (B : EndV) :
    myTransport A j k s (myTransport A i j s B) = myTransport A i k s B := by
  ext w
  simp [myTransport, A.cocycle i j k s hi hj hk, A.cocycle k j i s hk hj hi]

def myPushBy (α : ℂ → ℂ) (i : ι) (f : ℂ → EndV) (j : ι) (z : ℂ) : EndV :=
  let s := (e.chart j).symm z
  if z ∈ (e.chart j).target ∧ s ∈ O i then
    α (J j i s 1) • myTransport A i j s (f (e.chart i s)) else 0

lemma push_eq_myPushBy (i : ι) (f : ℂ → EndV) (j : ι) (z : ℂ) :
    push e A i f j z = myPushBy e A (fun c => c * star c) i f j z := rfl

lemma pushOne_eq_myPushBy (i : ι) (f : ℂ → EndV) (j : ι) (z : ℂ) :
    pushOne e A i f j z = myPushBy e A id i f j z := rfl

lemma myPushBy_eq_zero_of_not (α : ℂ → ℂ) (i : ι) (f : ℂ → EndV) (j : ι) (z : ℂ)
    (h : z ∉ (e.chart j).target ∨ (e.chart j).symm z ∉ O i) :
    myPushBy e A α i f j z = 0 := by
  unfold myPushBy; dsimp only
  exact if_neg (fun hn => h.elim (fun h1 => h1 hn.1) (fun h2 => h2 hn.2))

lemma myPushBy_add (α : ℂ → ℂ) (i : ι) (f g : ℂ → EndV) :
    myPushBy e A α i (f + g) = myPushBy e A α i f + myPushBy e A α i g := by
  ext j z w
  simp only [Pi.add_apply, ContinuousLinearMap.add_apply]
  unfold myPushBy; dsimp only
  by_cases h : z ∈ (e.chart j).target ∧ (e.chart j).symm z ∈ O i
  · rw [if_pos h, if_pos h, if_pos h]
    simp [map_add, smul_add]
  · rw [if_neg h, if_neg h, if_neg h]
    simp

lemma myPushBy_sub (α : ℂ → ℂ) (i : ι) (f g : ℂ → EndV) :
    myPushBy e A α i (f - g) = myPushBy e A α i f - myPushBy e A α i g := by
  ext j z w
  simp only [Pi.sub_apply, ContinuousLinearMap.sub_apply]
  unfold myPushBy; dsimp only
  by_cases h : z ∈ (e.chart j).target ∧ (e.chart j).symm z ∈ O i
  · rw [if_pos h, if_pos h, if_pos h]
    simp [map_sub, smul_sub]
  · rw [if_neg h, if_neg h, if_neg h]
    simp

lemma myPushBy_smul (α : ℂ → ℂ) (i : ι) (c : ℂ) (f : ℂ → EndV) :
    myPushBy e A α i (c • f) = c • myPushBy e A α i f := by
  ext j z w
  simp only [Pi.smul_apply, smul_apply]
  unfold myPushBy; dsimp only
  by_cases h : z ∈ (e.chart j).target ∧ (e.chart j).symm z ∈ O i
  · rw [if_pos h, if_pos h]
    simp only [Pi.smul_apply, map_smul, smul_apply]
    rw [smul_comm]
  · rw [if_neg h, if_neg h]
    simp

lemma push_add (i : ι) (f g : ℂ → EndV) :
    push e A i (f + g) = push e A i f + push e A i g :=
  myPushBy_add e A (fun c => c * star c) i f g

lemma push_sub (i : ι) (f g : ℂ → EndV) :
    push e A i (f - g) = push e A i f - push e A i g :=
  myPushBy_sub e A (fun c => c * star c) i f g

lemma push_smul (i : ι) (c : ℂ) (f : ℂ → EndV) :
    push e A i (c • f) = c • push e A i f :=
  myPushBy_smul e A (fun c => c * star c) i c f

lemma push_eq_zero_of_not (i : ι) (f : ℂ → EndV) (j : ι) (z : ℂ)
    (h : z ∉ (e.chart j).target ∨ (e.chart j).symm z ∉ O i) :
    push e A i f j z = 0 :=
  myPushBy_eq_zero_of_not e A (fun c => c * star c) i f j z h

include e in
lemma jac_mul' {s : S} (i j k : ι) (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
    J j i s 1 = J j k s 1 * J k i s 1 := by
  have h1 := e.change j k s hj hk
  have h2 := e.change k i s hk hi
  have h3 := e.change j i s hj hi
  have hdj : DifferentiableAt ℂ (e.chart k ∘ (e.chart j).symm) (e.chart j s) :=
    e.in_chart hj ((e.hol k).mdifferentiableAt ((O k).isOpen.mem_nhds hk))
  have hdk : DifferentiableAt ℂ (e.chart i ∘ (e.chart k).symm) (e.chart k s) :=
    e.in_chart hk ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))
  have heq : (e.chart i ∘ (e.chart j).symm) =ᶠ[𝓝 (e.chart j s)]
      (e.chart i ∘ (e.chart k).symm) ∘ (e.chart k ∘ (e.chart j).symm) := by
    have hcont : ContinuousAt (e.chart j).symm (e.chart j s) :=
      (e.chart j).symm.continuousAt ((e.chart j).map_source (e.mem hj))
    filter_upwards [hcont.eventually_mem
      (by rw [(e.chart j).left_inv (e.mem hj)]; exact (O k).isOpen.mem_nhds hk)] with z hz
    simp only [Function.comp_apply, (e.chart k).left_inv (e.mem hz)]
  have hcomp := heq.fderiv_eq.trans (fderiv_comp (e.chart j s)
    (by simpa [(e.chart j).left_inv (e.mem hj)] using hdk) hdj)
  have happ := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hcomp
  rw [← h3] at happ
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply,
    (e.chart j).left_inv (e.mem hj), ← h1, ← h2] at happ
  rw [happ]
  simpa only [smul_eq_mul, mul_one] using (J k i s).map_smul (J j k s 1) (1 : ℂ)

include e in
lemma jac_self' {s : S} (i : ι) (hi : s ∈ O i) : J i i s 1 = 1 := by
  have h := e.change i i s hi hi
  have heq : (e.chart i ∘ (e.chart i).symm) =ᶠ[𝓝 (e.chart i s)] id := by
    filter_upwards [(e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi))] with z hz
    exact (e.chart i).right_inv hz
  have hd := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (h.trans (heq.fderiv_eq.trans fderiv_id'))
  simpa using hd

include e in
lemma jac_ne_zero {s : S} (i j : ι) (hi : s ∈ O i) (hj : s ∈ O j) :
    J i j s 1 ≠ 0 := by
  intro h0
  have h1 := jac_mul' e i i j hi hi hj
  rw [jac_self' e i hi, h0, zero_mul] at h1
  exact one_ne_zero h1

lemma myPushBy_overlap (α : ℂ → ℂ) (hα : ∀ x y, α (x * y) = α x * α y)
    (i : ι) (f : ℂ → EndV) (j k : ι) {s : S} (hj : s ∈ O j) (hk : s ∈ O k) :
    myPushBy e A α i f j (e.chart j s) =
      α (J j k s 1) • (A.T k j s).comp
        ((myPushBy e A α i f k (e.chart k s)).comp (A.T j k s)) := by
  by_cases hi : s ∈ O i
  · unfold myPushBy
    rw [if_pos ⟨(e.chart j).map_source (e.mem hj), by rwa [(e.chart j).left_inv (e.mem hj)]⟩,
        if_pos ⟨(e.chart k).map_source (e.mem hk), by rwa [(e.chart k).left_inv (e.mem hk)]⟩,
        (e.chart j).left_inv (e.mem hj), (e.chart k).left_inv (e.mem hk),
        jac_mul' e i j k hi hj hk, hα]
    ext v
    simp only [myTransport, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, map_smul,
      A.cocycle i k j s hi hk hj, A.cocycle j k i s hj hk hi, smul_smul]
  · ext v
    rw [myPushBy_eq_zero_of_not e A α i f j _ (Or.inr (by rwa [(e.chart j).left_inv (e.mem hj)])),
        myPushBy_eq_zero_of_not e A α i f k _ (Or.inr (by rwa [(e.chart k).left_inv (e.mem hk)]))]
    simp

def coord' (i j : ι) : OpenPartialHomeomorph ℂ ℂ := (e.chart j).symm.trans (e.chart i)

lemma coord'_diff (i j : ι) : DifferentiableOn ℂ (coord' e i j) (coord' e i j).source := by
  intro z hz
  have hi : (e.chart j).symm z ∈ O i := by
    change _ ∈ (O i : Set S); rw [← e.source]; exact hz.2
  have hj : (e.chart j).symm z ∈ O j := by
    change _ ∈ (O j : Set S); rw [← e.source]; exact (e.chart j).map_target hz.1
  have h := e.in_chart hj ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))
  rw [(e.chart j).right_inv hz.1] at h
  exact h.differentiableWithinAt

def gauge' (i j : ι) (z : ℂ) : EndV →L[ℂ] EndV := myTransport A i j ((e.chart j).symm z)

lemma gauge'_diff (i j : ι) : DifferentiableOn ℂ (gauge' e A i j) (coord' e i j).source := by
  intro z hz
  let x := (e.chart j).symm z
  have hi : x ∈ O i := by change _ ∈ (O i : Set S); rw [← e.source]; exact hz.2
  have hj : x ∈ O j := by change _ ∈ (O j : Set S); rw [← e.source]; exact (e.chart j).map_target hz.1
  have hx : e.chart j x = z := (e.chart j).right_inv hz.1
  have h (l m : ι) (hl : x ∈ O l) (hm : x ∈ O m) :
      DifferentiableAt ℂ (A.T l m ∘ (e.chart j).symm) z := by
    have h' := e.in_chart hj ((A.hol l m).mdifferentiableAt
      (((O l).isOpen.inter (O m).isOpen).mem_nhds (show x ∈ (O l ∩ O m : Set S) from ⟨hl, hm⟩)))
    rwa [hx] at h'
  let c := ContinuousLinearMap.compL ℂ V V V
  exact ((c.differentiableAt.comp z (h i j hi hj)).clm_comp
    (c.flip.differentiableAt.comp z (h j i hj hi))).differentiableWithinAt

lemma myPushBy_local (α : ℂ → ℂ) (i : ι) (f : ℂ → EndV) (j : ι)
    {z : ℂ} (hz : z ∈ (coord' e i j).source) :
    myPushBy e A α i f j =ᶠ[𝓝 z] fun w =>
      α (deriv (coord' e i j) w) • gauge' e A i j w (f (coord' e i j w)) := by
  filter_upwards [(coord' e i j).open_source.mem_nhds hz] with w hw
  have hi : (e.chart j).symm w ∈ O i := by change _ ∈ (O i : Set S); rw [← e.source]; exact hw.2
  have hj : (e.chart j).symm w ∈ O j := by
    change _ ∈ (O j : Set S); rw [← e.source]; exact (e.chart j).map_target hw.1
  have hd := e.change j i ((e.chart j).symm w) hj hi
  rw [(e.chart j).right_inv hw.1] at hd
  dsimp only [myPushBy]
  rw [if_pos ⟨hw.1, hi⟩, hd, fderiv_apply_one_eq_deriv]
  rfl

lemma myPushBy_away [T2Space S] (α : ℂ → ℂ) (i : ι) (f : ℂ → EndV)
    {M : Set ℂ} (hM : IsCompact M) (hMs : M ⊆ (e.chart i).target) (hf0 : ∀ z ∉ M, f z = 0)
    (j : ι) {z : ℂ} (hz : z ∈ (e.chart j).target)
    (hi : (e.chart j).symm z ∉ (e.chart i).symm '' M) :
    myPushBy e A α i f j =ᶠ[𝓝 z] fun _ => 0 := by
  let S_M := (e.chart i).symm '' M
  have hS : IsCompact S_M := hM.image_of_continuousOn ((e.chart i).symm.continuousOn.mono hMs)
  filter_upwards [(e.chart j).open_target.mem_nhds hz,
    ((e.chart j).continuousAt_symm hz).preimage_mem_nhds (hS.isClosed.isOpen_compl.mem_nhds hi)] with w hw hwS
  unfold myPushBy; dsimp only
  split_ifs with h
  · have hm : e.chart i ((e.chart j).symm w) ∉ M := by
      intro hm
      exact hwS ⟨_, hm, (e.chart i).left_inv (e.mem h.2)⟩
    rw [hf0 _ hm, map_zero, smul_zero]
  · rfl

lemma myPushBy_continuousOn [T2Space S] (α : ℂ → ℂ) (hα : Continuous α)
    (i : ι) (f : ℂ → EndV) (hf : Continuous f)
    {M : Set ℂ} (hM : IsCompact M) (hMs : M ⊆ (e.chart i).target) (hf0 : ∀ z ∉ M, f z = 0)
    (j : ι) : ContinuousOn (myPushBy e A α i f j) (e.chart j).target := by
  intro z hz
  by_cases hs : (e.chart j).symm z ∈ (e.chart i).symm '' M
  · obtain ⟨u, hu, he⟩ := hs
    have hi : (e.chart j).symm z ∈ O i := by
      rw [← he]; change (e.chart i).symm u ∈ (O i : Set S); rw [← e.source]
      exact (e.chart i).map_target (hMs hu)
    have hxz : z ∈ (coord' e i j).source := ⟨hz, e.mem hi⟩
    have hc := (coord'_diff e i j).analyticOnNhd (coord' e i j).open_source z hxz
    have hg := ((gauge'_diff e A i j).continuousOn.continuousAt
      ((coord' e i j).open_source.mem_nhds hxz))
    have hcont : ContinuousAt
        (fun w => α (deriv (coord' e i j) w) • gauge' e A i j w (f (coord' e i j w))) z :=
      ((hα.continuousAt.comp hc.deriv.continuousAt).smul
        (hg.clm_apply (hf.continuousAt.comp hc.continuousAt)))
    exact (hcont.congr_of_eventuallyEq (myPushBy_local e A α i f j hxz)).continuousWithinAt
  · exact (continuousAt_const.congr_of_eventuallyEq
      (myPushBy_away e A α i f hM hMs hf0 j hz hs)).continuousWithinAt

lemma myPushBy_smoothAt [T2Space S] (α : ℂ → ℂ) (hα : ContDiff ℝ ∞ α)
    (i : ι) (f : ℂ → EndV) {M : Set ℂ} (hM : IsCompact M) (hMs : M ⊆ (e.chart i).target)
    (hf0 : ∀ z ∉ M, f z = 0) (j : ι) {z : ℂ} (hz : z ∈ (e.chart j).target)
    (hf : (e.chart j).symm z ∈ O i → ContDiffAt ℝ ∞ f (e.chart i ((e.chart j).symm z))) :
    ContDiffAt ℝ ∞ (myPushBy e A α i f j) z := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  by_cases hs : (e.chart j).symm z ∈ (e.chart i).symm '' M
  · obtain ⟨u, hu, he⟩ := hs
    have hi : (e.chart j).symm z ∈ O i := by
      rw [← he]; change (e.chart i).symm u ∈ (O i : Set S); rw [← e.source]
      exact (e.chart i).map_target (hMs hu)
    have hx : z ∈ (coord' e i j).source := ⟨hz, e.mem hi⟩
    have hc := (coord'_diff e i j).analyticOnNhd (coord' e i j).open_source z hx
    have ht : AnalyticAt ℂ (gauge' e A i j) z :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (((coord' e i j).open_source.eventually_mem hx).mono fun w hw =>
          (gauge'_diff e A i j).differentiableAt ((coord' e i j).open_source.mem_nhds hw))
    have huR : ContDiffAt ℝ ∞ (coord' e i j) z := hc.contDiffAt.restrict_scalars ℝ
    have hvR : ContDiffAt ℝ ∞ (gauge' e A i j) z := ht.contDiffAt.restrict_scalars ℝ
    have hdR : ContDiffAt ℝ ∞ (deriv (coord' e i j)) z := hc.deriv.contDiffAt.restrict_scalars ℝ
    have hev : ContDiff ℂ ∞ (fun p : (EndV →L[ℂ] EndV) × EndV => p.1 p.2) :=
      contDiff_fst.clm_apply contDiff_snd
    have hf' : ContDiffAt ℝ ∞ f (coord' e i j z) := hf hi
    have hev' := (hev.restrict_scalars ℝ).contDiffAt.comp z (hvR.prodMk (hf'.comp z huR))
    exact ((hα.contDiffAt.comp z hdR).smul hev').congr_of_eventuallyEq
      (myPushBy_local e A α i f j hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (myPushBy_away e A α i f hM hMs hf0 j hz hs)

lemma continuous_mul_cutoff_subtype {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
    {K : Set ℂ} (hK : IsCompact K) (α : ℂ → ℂ) (hα : Continuous α)
    (h0 : ∀ z ∉ K, α z = 0) (g : C(↥K, E₀)) :
    Continuous (fun z => if hz : z ∈ K then α z • g ⟨z, hz⟩ else 0) := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let F : ℂ → E₀ := fun z => if hz : z ∈ K then α z • g ⟨z, hz⟩ else 0
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hαz : α z = 0
  · change Tendsto F (𝓝 z) (𝓝 (F z))
    have hFz : F z = 0 := by
      dsimp only [F]; split_ifs <;> simp [hαz]
    rw [hFz, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun w => ‖α w‖ * ‖g‖) (𝓝 z) (𝓝 (‖α z‖ * ‖g‖)) :=
      hα.continuousAt.norm.mul tendsto_const_nhds
    rw [hαz, norm_zero, zero_mul] at hlim
    refine squeeze_zero (fun w => norm_nonneg _) (fun w => ?_) hlim
    by_cases hwK : w ∈ K
    · dsimp only [F]
      rw [dif_pos hwK, norm_smul]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm ⟨w, hwK⟩) (norm_nonneg _)
    · dsimp only [F]
      rw [dif_neg hwK, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · let U : Set ℂ := {w | α w ≠ 0}
    have hUopen : IsOpen U := isOpen_ne.preimage hα
    have hzU : z ∈ U := hαz
    have hUK : U ⊆ K := fun w hw => by_contra fun hk => hw (h0 w hk)
    have hcon : ContinuousOn F U := by
      rw [continuousOn_iff_continuous_restrict]
      have hres : U.domRestrict F = fun u : U => α u.1 • g ⟨u.1, hUK u.2⟩ := by
        ext u; exact dif_pos (hUK u.2)
      rw [hres]
      exact (hα.comp continuous_subtype_val).smul
        (g.continuous.comp (continuous_subtype_val.subtype_mk _))
    exact hcon.continuousAt (hUopen.mem_nhds hzU)

lemma hasCompactSupport_of_subset_compact {E₀ : Type*} [Zero E₀] {f : ℂ → E₀}
    {K : Set ℂ} (hK : IsCompact K) (hf0 : ∀ z ∉ K, f z = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ K := by
  have ht : tsupport f ⊆ K := closure_minimal (fun z hz => by_contra fun hk => hz (hf0 z hk)) hK.isClosed
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport f) ht, ht⟩

lemma dbar_singular_pole_of_ne {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) {w : ℂ} (B : W →L[ℂ] W)
    {u : ℂ} (hu : u ≠ w) :
    dbar (fun z => if z = w then 0 else (-φ z * cauchyKernel (z - w)) • B) u 1 =
      pole φ w u • B := by
  let S₀ : ℂ →L[ℂ] (W →L[ℂ] W) := (ContinuousLinearMap.lsmul ℂ ℂ).flip B
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk' : DifferentiableAt ℂ (fun t => cauchyKernel (t - w)) u := by
    unfold cauchyKernel
    exact ((differentiableAt_const (Real.pi : ℂ)).mul (differentiableAt_id.sub_const w)).inv
      (mul_ne_zero hpi (sub_ne_zero.mpr hu))
  have hs : DifferentiableAt ℝ (fun t => -φ t * cauchyKernel (t - w)) u :=
    (hφ.differentiable (by simp) u).neg.mul (hk'.restrictScalars ℝ)
  have h_away : (fun z => if z = w then 0 else (-φ z * cauchyKernel (z - w)) • B) =ᶠ[𝓝 u]
      S₀ ∘ (fun t => -φ t * cauchyKernel (t - w)) := by
    filter_upwards [isOpen_ne.mem_nhds hu] with t ht
    exact if_neg ht
  have hcomp := dbar_holomorphic_comp (f := fun t => -φ t * cauchyKernel (t - w))
    S₀.differentiableAt hs 1
  rw [S₀.fderiv] at hcomp
  change dbar (S₀ ∘ (fun t => -φ t * cauchyKernel (t - w))) u 1 =
    S₀ (dbar (fun t => -φ t * cauchyKernel (t - w)) u 1) at hcomp
  rw [dbar_congr_germ h_away, hcomp, pole_dbar hφ hu]
  rfl

lemma dbar_pushOne_singular [T2Space S] (i : ι) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {L : Set ℂ} (hL : IsCompact L) (hLs : L ⊆ (e.chart i).target)
    {wpt : ℂ} {spt : S} (hspt : spt ∈ O i) (hwpt : wpt = e.chart i spt) (B : EndV)
    {p : ℂ → EndV}
    (hp_def : ∀ z, p z = if z = wpt then 0 else (-φ z * cauchyKernel (z - wpt)) • B)
    (hp_supp : ∀ z ∉ L, p z = 0)
    (hp_sm : ∀ z, z ≠ wpt → ContDiffAt ℝ ∞ p z)
    (k : ι) {z : ℂ} (hz : z ∈ (e.chart k).target) (hzs₀ : (e.chart k).symm z ≠ spt) :
    dbar (pushOne e A i p k) z 1 = push e A i (fun u => pole φ wpt u • B) k z := by
  have hsupp := hasCompactSupport_of_subset_compact hL hp_supp
  have hdiff_at : (e.chart k).symm z ∈ O i → DifferentiableAt ℝ p (e.chart i ((e.chart k).symm z)) := by
    intro hik
    have hne : e.chart i ((e.chart k).symm z) ≠ wpt := by
      rw [hwpt]
      exact fun he => hzs₀ ((e.chart i).injOn (e.mem hik) (e.mem hspt) he)
    exact (hp_sm _ hne).differentiableAt (by simp)
  rw [dbar_pushOne_at e A p i hsupp.1 (hsupp.2.trans hLs) k z hz hdiff_at]
  by_cases hik : (e.chart k).symm z ∈ O i
  · have hsk : (e.chart k).symm z ∈ O k := by
      change _ ∈ (O k : Set S); rw [← e.source]; exact (e.chart k).map_target hz
    have hzk : z = e.chart k ((e.chart k).symm z) := ((e.chart k).right_inv hz).symm
    rw [hzk, push_chart e A i _ k hik hsk, push_chart e A i _ k hik hsk]
    have hne : e.chart i ((e.chart k).symm z) ≠ wpt := by
      rw [hwpt]
      exact fun he => hzs₀ ((e.chart i).injOn (e.mem hik) (e.mem hspt) he)
    have hpeq : p = fun u => if u = wpt then 0 else (-φ u * cauchyKernel (u - wpt)) • B := funext hp_def
    rw [hpeq, dbar_singular_pole_of_ne hφ B hne]
  · rw [push_eq_zero_of_not e A i _ k z (Or.inr hik),
        push_eq_zero_of_not e A i _ k z (Or.inr hik)]

end PushHelpers

section CutoffAndOverlap

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "EndV" => V →L[ℂ] V

theorem pole_cutoff_exact {i : ι} {w : ℂ}
    {φ₁ : ℂ → ℂ} (hφ₁ : ContDiff ℝ ∞ φ₁) (hcφ₁ : HasCompactSupport φ₁)
    (htφ₁ : tsupport φ₁ ⊆ (e.chart i).target) (hw₁ : ∀ᶠ u in 𝓝 w, φ₁ u = 1)
    {φ₂ : ℂ → ℂ} (hφ₂ : ContDiff ℝ ∞ φ₂) (hcφ₂ : HasCompactSupport φ₂)
    (htφ₂ : tsupport φ₂ ⊆ (e.chart i).target) (hw₂ : ∀ᶠ u in 𝓝 w, φ₂ u = 1)
    (B : EndV) :
    ExactDensity e A
      (push e A i (fun u => pole φ₁ w u • B) - push e A i (fun u => pole φ₂ w u • B)) := by
  let g : ℂ → EndV := fun u =>
    if u = w then 0 else (-(φ₁ u - φ₂ u) * cauchyKernel (u - w)) • B
  have hg_zero : g =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [hw₁, hw₂] with u hu₁ hu₂
    dsimp only [g]; split_ifs <;> simp [hu₁, hu₂]
  have hg_sm : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u = w
    · subst hu; exact contDiffAt_const.congr_of_eventuallyEq hg_zero
    · have h_away : g =ᶠ[𝓝 u] fun t => (-(φ₁ t - φ₂ t) * cauchyKernel (t - w)) • B := by
        filter_upwards [isOpen_ne.mem_nhds hu] with t ht; exact if_neg ht
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hsm_k : ContDiffAt ℝ ∞ (fun t : ℂ => cauchyKernel (t - w)) u := by
        unfold cauchyKernel
        exact ((contDiffAt_const (c := (Real.pi : ℂ))).mul (contDiffAt_id.sub contDiffAt_const)).inv
          (mul_ne_zero hpi (sub_ne_zero.mpr hu))
      exact (((hφ₁.contDiffAt.sub hφ₂.contDiffAt).neg.mul hsm_k).smul
        contDiffAt_const).congr_of_eventuallyEq h_away
  have hg_supp : HasCompactSupport g ∧ tsupport g ⊆ (e.chart i).target := by
    have ht : tsupport g ⊆ tsupport φ₁ ∪ tsupport φ₂ := by
      apply closure_minimal _ ((isClosed_tsupport φ₁).union (isClosed_tsupport φ₂))
      intro u hu
      by_contra hn
      rw [mem_union, not_or] at hn
      have h1 : φ₁ u = 0 := (notMem_tsupport_iff_eventuallyEq.mp hn.1).eq_of_nhds
      have h2 : φ₂ u = 0 := (notMem_tsupport_iff_eventuallyEq.mp hn.2).eq_of_nhds
      apply hu; dsimp only [g]; split_ifs <;> simp [h1, h2]
    exact ⟨(hcφ₁.union hcφ₂).of_isClosed_subset (isClosed_tsupport g) ht,
      ht.trans (Set.union_subset htφ₁ htφ₂)⟩
  have hd_eq : (fun u => pole φ₁ w u • B - pole φ₂ w u • B) = fun u => dbar g u 1 := by
    funext u
    by_cases hu : u = w
    · subst hu
      rw [dbar_congr_germ hg_zero, dbar_zero_fn]
      have hp1 : pole φ₁ u u = 0 := (pole_zero hw₁).eq_of_nhds
      have hp2 : pole φ₂ u u = 0 := (pole_zero hw₂).eq_of_nhds
      simp [hp1, hp2]
    · let S₀ : ℂ →L[ℂ] EndV := (ContinuousLinearMap.lsmul ℂ ℂ).flip B
      have h_away₁ : (fun t => (-φ₁ t * cauchyKernel (t - w)) • B) =ᶠ[𝓝 u]
          fun z => if z = w then 0 else (-φ₁ z * cauchyKernel (z - w)) • B :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hu) fun _ ht => (if_neg ht).symm
      have h_away₂ : (fun t => (-φ₂ t * cauchyKernel (t - w)) • B) =ᶠ[𝓝 u]
          fun z => if z = w then 0 else (-φ₂ z * cauchyKernel (z - w)) • B :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hu) fun _ ht => (if_neg ht).symm
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hk' : DifferentiableAt ℂ (fun t => cauchyKernel (t - w)) u := by
        unfold cauchyKernel
        exact ((differentiableAt_const (Real.pi : ℂ)).mul (differentiableAt_id.sub_const w)).inv
          (mul_ne_zero hpi (sub_ne_zero.mpr hu))
      have hd₁ : dbar (fun t => (-φ₁ t * cauchyKernel (t - w)) • B) u 1 = pole φ₁ w u • B := by
        rw [dbar_congr_germ h_away₁]; exact dbar_singular_pole_of_ne hφ₁ B hu
      have hd₂ : dbar (fun t => (-φ₂ t * cauchyKernel (t - w)) • B) u 1 = pole φ₂ w u • B := by
        rw [dbar_congr_germ h_away₂]; exact dbar_singular_pole_of_ne hφ₂ B hu
      have h1 : DifferentiableAt ℝ (fun t => (-φ₁ t * cauchyKernel (t - w)) • B) u :=
        (S₀.differentiableAt.restrictScalars ℝ).comp u
          ((hφ₁.differentiable (by simp) u).neg.mul (hk'.restrictScalars ℝ))
      have h2 : DifferentiableAt ℝ (fun t => (-φ₂ t * cauchyKernel (t - w)) • B) u :=
        (S₀.differentiableAt.restrictScalars ℝ).comp u
          ((hφ₂.differentiable (by simp) u).neg.mul (hk'.restrictScalars ℝ))
      have h_diff_loc : g =ᶠ[𝓝 u] fun t =>
          (-φ₁ t * cauchyKernel (t - w)) • B - (-φ₂ t * cauchyKernel (t - w)) • B := by
        filter_upwards [isOpen_ne.mem_nhds hu] with t ht
        dsimp only [g]; rw [if_neg ht]
        ext v₀; simp only [ContinuousLinearMap.sub_apply, smul_apply]
        rw [← sub_smul]; congr 1; ring
      rw [dbar_congr_germ h_diff_loc]
      change _ = dbar ((fun t => (-φ₁ t * cauchyKernel (t - w)) • B) -
        (fun t => (-φ₂ t * cauchyKernel (t - w)) • B)) u 1
      rw [dbar_sub_fn h1 h2, hd₁, hd₂]
  have h_eq : push e A i (fun u => pole φ₁ w u • B) - push e A i (fun u => pole φ₂ w u • B) =
      push e A i (fun u => dbar g u 1) := by
    rw [← push_sub, ← hd_eq]; rfl
  rw [h_eq]
  exact exact_push e A g i hg_sm hg_supp.1 hg_supp.2

private structure OverlapSetup {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (e : CurveFrames O J) (A : Remak.Bundle O V)
    (i j : ι) (s₀ : S) (B : V →L[ℂ] V) where
  hi : s₀ ∈ O i
  hj : s₀ ∈ O j
  H : ℂ → ℂ
  U₀ : Set ℂ
  hU₀ : IsOpen U₀
  hw_i_U₀ : e.chart i s₀ ∈ U₀
  hU₀_src : U₀ ⊆ (coord' e j i).source
  hU₀_ne : ∀ z ∈ U₀, H z ≠ 0
  hH_diff : DifferentiableOn ℂ H (coord' e j i).source
  hH_wi : H (e.chart i s₀) = deriv (coord' e j i) (e.chart i s₀)
  hH_slope : ∀ z, (z - e.chart i s₀) * H z = coord' e j i z - e.chart j s₀
  L_i : Set ℂ
  hLi : IsCompact L_i
  hLi_U₀ : L_i ⊆ U₀
  φ_i : ℂ → ℂ
  hφi : ContDiff ℝ ∞ φ_i
  hcφi : HasCompactSupport φ_i
  hφi_zero : ∀ z ∉ L_i, φ_i z = 0
  hts_φi_Li : tsupport φ_i ⊆ L_i
  hts_φi_tgt : tsupport φ_i ⊆ (e.chart i).target
  hφi_nhds : ∀ᶠ z in 𝓝 (e.chart i s₀), φ_i z = 1
  L_j : Set ℂ
  hLj : IsCompact L_j
  hLj_tgt : L_j ⊆ (coord' e j i).target
  φ_j : ℂ → ℂ
  hφj : ContDiff ℝ ∞ φ_j
  hcφj : HasCompactSupport φ_j
  hφj_zero : ∀ u ∉ L_j, φ_j u = 0
  hts_φj_tgt : tsupport φ_j ⊆ (e.chart j).target
  hφj_nhds : ∀ᶠ u in 𝓝 (e.chart j s₀), φ_j u = 1
  hφj_pull : ∀ z ∈ (coord' e j i).source, φ_j (coord' e j i z) = φ_i z
  M : ℂ → (V →L[ℂ] V)
  hM_eq : ∀ z, M z = gauge' e A j i z (myTransport A i j s₀ B)
  hM_diff : DifferentiableOn ℂ M U₀
  hM_wi : M (e.chart i s₀) = B
  Q : ℂ → (V →L[ℂ] V)
  hQ_eq : ∀ z, Q z = (deriv (coord' e j i) z / H z) • M z - B
  hQ_diff : DifferentiableOn ℂ Q U₀
  hQ_wi : Q (e.chart i s₀) = 0
  G : ℂ → (V →L[ℂ] V)
  hG_eq : G = dslope Q (e.chart i s₀)
  hG_diff : DifferentiableOn ℂ G U₀

private noncomputable def buildOverlapSetup {i j : ι} {s₀ : S}
    (hi : s₀ ∈ O i) (hj : s₀ ∈ O j) (B : EndV) : OverlapSetup e A i j s₀ B := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  haveI : CompleteSpace EndV := FiniteDimensional.complete ℂ EndV
  let w_i := e.chart i s₀
  let w_j := e.chart j s₀
  let g := coord' e j i
  have hw_i_src : w_i ∈ g.source := by
    refine ⟨(e.chart i).map_source (e.mem hi), ?_⟩
    change (e.chart i).symm (e.chart i s₀) ∈ (e.chart j).source
    rw [(e.chart i).left_inv (e.mem hi)]
    exact e.mem hj
  have hg_wi : g w_i = w_j := by simp [g, coord', w_i, (e.chart i).left_inv (e.mem hi), w_j]
  have hg_diff : DifferentiableOn ℂ g g.source := coord'_diff e j i
  let H : ℂ → ℂ := dslope g w_i
  have hH_wi : H w_i = deriv g w_i := dslope_same g w_i
  have hderiv_wi : deriv g w_i = J i j s₀ 1 := by
    have hc := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (e.change i j s₀ hi hj)
    rw [fderiv_apply_one_eq_deriv] at hc
    exact hc.symm
  have hH_ne_wi : H w_i ≠ 0 := by rw [hH_wi, hderiv_wi]; exact jac_ne_zero e i j hi hj
  have hH_diff : DifferentiableOn ℂ H g.source :=
    (Complex.differentiableOn_dslope (g.open_source.mem_nhds hw_i_src)).mpr hg_diff
  let U₀ : Set ℂ := {z ∈ g.source | H z ≠ 0}
  have hU₀_open : IsOpen U₀ := by
    have hcont : ContinuousOn H g.source := hH_diff.continuousOn
    rw [continuousOn_iff_continuous_restrict] at hcont
    have hsub : U₀ = Subtype.val '' {u : g.source | H u.1 ≠ 0} := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz1⟩, hz2, rfl⟩
      · rintro ⟨⟨z, hz1⟩, hz2, rfl⟩; exact ⟨hz1, hz2⟩
    rw [hsub]
    exact g.open_source.isOpenMap_subtype_val _ (isOpen_ne.preimage hcont)
  have hw_i_U₀ : w_i ∈ U₀ := ⟨hw_i_src, hH_ne_wi⟩
  have h_cut := planar_cutoff isCompact_singleton hU₀_open (Set.singleton_subset_iff.mpr hw_i_U₀)
  let L_i := h_cut.choose
  let φ_i_real := h_cut.choose_spec.choose
  have hLi : IsCompact L_i := h_cut.choose_spec.choose_spec.1
  have hLi_sub : L_i ⊆ U₀ := h_cut.choose_spec.choose_spec.2.1
  have hφi_sm : ContDiff ℝ ∞ φ_i_real := h_cut.choose_spec.choose_spec.2.2.1
  have hφi0 : ∀ z ∉ L_i, φ_i_real z = 0 := h_cut.choose_spec.choose_spec.2.2.2.2.1
  have hφi1 : ∀ z ∈ ({w_i} : Set ℂ), ∀ᶠ w in 𝓝 z, φ_i_real w = 1 :=
    h_cut.choose_spec.choose_spec.2.2.2.2.2
  let φ_i : ℂ → ℂ := fun z => (φ_i_real z : ℂ)
  have hφi : ContDiff ℝ ∞ φ_i := Complex.ofRealCLM.contDiff.comp hφi_sm
  have hts_φi_Li : tsupport φ_i ⊆ L_i :=
    closure_minimal (fun z hz => by_contra fun hn => hz (by simp [φ_i, hφi0 z hn])) hLi.isClosed
  have hcφi : HasCompactSupport φ_i := hLi.of_isClosed_subset (isClosed_tsupport _) hts_φi_Li
  have hLi_src : L_i ⊆ g.source := hLi_sub.trans fun _ h => h.1
  have hts_φi_tgt : tsupport φ_i ⊆ (e.chart i).target := (hts_φi_Li.trans hLi_src).trans fun _ hz => hz.1
  have hφi_nhds : ∀ᶠ z in 𝓝 w_i, φ_i z = 1 :=
    (hφi1 w_i rfl).mono fun z hz => by simp [φ_i, hz]
  let L_j : Set ℂ := g '' L_i
  have hLj : IsCompact L_j := hLi.image_of_continuousOn (hg_diff.continuousOn.mono hLi_src)
  have hLj_tgt : L_j ⊆ g.target := Set.image_subset_iff.mpr fun z hz => g.map_source (hLi_src hz)
  let φ_j : ℂ → ℂ := fun u => if u ∈ g.target then φ_i (g.symm u) else 0
  have hφj_zero : ∀ u ∉ L_j, φ_j u = 0 := by
    intro u hu; dsimp only [φ_j]; split_ifs with hut
    · by_contra hn
      have hmem : g.symm u ∈ tsupport φ_i := subset_closure (show g.symm u ∈ Function.support φ_i from hn)
      exact hu ⟨g.symm u, hts_φi_Li hmem, g.right_inv hut⟩
    · rfl
  have hφj : ContDiff ℝ ∞ φ_j := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ L_j
    · have hut : u ∈ g.target := hLj_tgt hu
      have hgs_anal : AnalyticAt ℂ g.symm u :=
        (coord'_diff e i j).analyticOnNhd (coord' e i j).open_source u ⟨hut.1, hut.2⟩
      have hsm' := hφi.contDiffAt.comp u (hgs_anal.contDiffAt.restrict_scalars ℝ)
      apply hsm'.congr_of_eventuallyEq
      filter_upwards [g.open_target.mem_nhds hut] with t ht
      dsimp only [φ_j]
      exact if_pos ht
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hLj.isClosed.isOpen_compl.mem_nhds hu] with t ht
      exact hφj_zero t ht
  have hcφj_supp := hasCompactSupport_of_subset_compact hLj hφj_zero
  have hts_φj_tgt : tsupport φ_j ⊆ (e.chart j).target :=
    hcφj_supp.2.trans (hLj_tgt.trans fun _ hu => hu.1)
  have hφj_nhds : ∀ᶠ u in 𝓝 w_j, φ_j u = 1 := by
    have hw_j_tgt : w_j ∈ g.target := by rw [← hg_wi]; exact g.map_source hw_i_src
    have hcont : ContinuousAt g.symm w_j := g.symm.continuousOn.continuousAt (g.open_target.mem_nhds hw_j_tgt)
    have hsym_wj : g.symm w_j = w_i := by rw [← hg_wi, g.left_inv hw_i_src]
    filter_upwards [g.open_target.mem_nhds hw_j_tgt, hcont.eventually (by rwa [hsym_wj])] with u hu hu1
    dsimp only [φ_j]
    rw [if_pos hu]; exact hu1
  let B' := myTransport A i j s₀ B
  let M : ℂ → EndV := fun z => gauge' e A j i z B'
  have hM_diff : DifferentiableOn ℂ M U₀ := fun z hz =>
    ((gauge'_diff e A j i).differentiableAt (g.open_source.mem_nhds hz.1)).clm_apply
      (differentiableAt_const B') |>.differentiableWithinAt
  have hM_wi : M w_i = B := by
    change myTransport A j i ((e.chart i).symm (e.chart i s₀)) (myTransport A i j s₀ B) = B
    rw [(e.chart i).left_inv (e.mem hi)]
    exact (myTransport_cocycle A i j i hi hj hi B).trans (myTransport_refl A i hi B)
  let Q : ℂ → EndV := fun z => (deriv g z / H z) • M z - B
  have hQ_diff : DifferentiableOn ℂ Q U₀ := fun z hz =>
    ((((hg_diff.analyticOnNhd g.open_source z hz.1).deriv.differentiableAt.div
      (hH_diff.differentiableAt (g.open_source.mem_nhds hz.1)) hz.2).smul
      (hM_diff.differentiableAt (hU₀_open.mem_nhds hz))).sub
      (differentiableAt_const B)).differentiableWithinAt
  have hQ_wi : Q w_i = 0 := by
    have hdiv : deriv g w_i / H w_i = 1 := by rw [hH_wi]; exact div_self (by rwa [← hH_wi])
    simp [Q, hdiv, hM_wi]
  let G : ℂ → EndV := dslope Q w_i
  have hG_diff : DifferentiableOn ℂ G U₀ :=
    (Complex.differentiableOn_dslope (hU₀_open.mem_nhds hw_i_U₀)).mpr hQ_diff
  exact
    { hi := hi, hj := hj, H := H, U₀ := U₀, hU₀ := hU₀_open, hw_i_U₀ := hw_i_U₀,
      hU₀_src := fun _ h => h.1, hU₀_ne := fun _ h => h.2, hH_diff := hH_diff, hH_wi := hH_wi,
      hH_slope := fun z => by
        change (z - w_i) • H z = g z - w_j
        rw [← hg_wi]
        exact sub_smul_dslope g w_i z,
      L_i := L_i, hLi := hLi, hLi_U₀ := hLi_sub, φ_i := φ_i, hφi := hφi, hcφi := hcφi,
      hφi_zero := fun z hz => by simp [φ_i, hφi0 z hz],
      hts_φi_Li := hts_φi_Li, hts_φi_tgt := hts_φi_tgt, hφi_nhds := hφi_nhds,
      L_j := L_j, hLj := hLj, hLj_tgt := hLj_tgt, φ_j := φ_j, hφj := hφj, hcφj := hcφj_supp.1,
      hφj_zero := hφj_zero, hts_φj_tgt := hts_φj_tgt, hφj_nhds := hφj_nhds,
      hφj_pull := fun z hz => by dsimp only [φ_j]; rw [if_pos (g.map_source hz), g.left_inv hz],
      M := M, hM_eq := fun _ => rfl, hM_diff := hM_diff, hM_wi := hM_wi,
      Q := Q, hQ_eq := fun _ => rfl, hQ_diff := hQ_diff, hQ_wi := hQ_wi,
      G := G, hG_eq := rfl, hG_diff := hG_diff }

private lemma overlap_singular_diff {i j : ι} {s₀ : S} {B : EndV}
    (D : OverlapSetup e A i j s₀ B) :
    let p_i : ℂ → EndV := fun z =>
      if z = e.chart i s₀ then 0 else (-D.φ_i z * cauchyKernel (z - e.chart i s₀)) • B
    let p_j : ℂ → EndV := fun u =>
      if u = e.chart j s₀ then 0 else (-D.φ_j u * cauchyKernel (u - e.chart j s₀)) • myTransport A i j s₀ B
    ∀ᶠ z in 𝓝 (e.chart i s₀), z ≠ e.chart i s₀ →
      pushOne e A i p_i i z - pushOne e A j p_j i z = (Real.pi : ℂ)⁻¹ • D.G z := by
  intro p_i p_j
  let w_i := e.chart i s₀
  let w_j := e.chart j s₀
  let g := coord' e j i
  filter_upwards [D.hU₀.mem_nhds D.hw_i_U₀, D.hφi_nhds] with z hzU hφ1 hne
  have hz_src : z ∈ g.source := D.hU₀_src hzU
  have hs_i : (e.chart i).symm z ∈ O i := by
    change _ ∈ (O i : Set S); rw [← e.source]; exact (e.chart i).map_target hz_src.1
  have hs_j : (e.chart i).symm z ∈ O j := by
    change _ ∈ (O j : Set S); rw [← e.source]; exact hz_src.2
  let s := (e.chart i).symm z
  have hsz : e.chart i s = z := (e.chart i).right_inv hz_src.1
  have hpi_val : pushOne e A i p_i i z = (-cauchyKernel (z - w_i)) • B := by
    rw [← hsz, pushOne_chart e A i _ i hs_i hs_i, hsz]
    change J i i s 1 • myTransport A i i s (p_i z) = _
    rw [jac_self' e i hs_i, one_smul, myTransport_refl A i hs_i]
    dsimp only [p_i]
    rw [if_neg hne, hφ1]
    simp [w_i]
  have hw_i_src : w_i ∈ g.source := D.hU₀_src D.hw_i_U₀
  have hg_eq : e.chart j s = g z := by simp [g, coord', s]
  have hgj_ne : g z ≠ w_j := by
    intro heq
    have hgw : g w_i = w_j := by simp [g, coord', w_i, (e.chart i).left_inv (e.mem D.hi), w_j]
    rw [← hgw] at heq
    exact hne (g.injOn hz_src hw_i_src heq)
  have hderiv_eq : J i j s 1 = deriv g z := by
    have hc := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (e.change i j s hs_i hs_j)
    rw [hsz, fderiv_apply_one_eq_deriv] at hc
    exact hc
  have hφj_val : D.φ_j (g z) = 1 := (D.hφj_pull z hz_src).trans hφ1
  have hpj_val : pushOne e A j p_j i z =
      (-(deriv g z * cauchyKernel (g z - w_j))) • D.M z := by
    rw [← hsz, pushOne_chart e A j _ i hs_j hs_i, hg_eq]
    change J i j s 1 • myTransport A j i s (p_j (g z)) = _
    dsimp only [p_j]
    rw [if_neg hgj_ne, hφj_val, map_smul, hderiv_eq, hsz, D.hM_eq z]
    change deriv g z • (-1 * cauchyKernel (g z - w_j)) •
        myTransport A j i ((e.chart i).symm z) (myTransport A i j s₀ B) =
      -(deriv g z * cauchyKernel (g z - w_j)) •
        myTransport A j i ((e.chart i).symm z) (myTransport A i j s₀ B)
    rw [smul_smul]
    congr 1; ring
  have hgz_slope : g z - w_j = (z - w_i) * D.H z := (D.hH_slope z).symm
  have hG_slope : D.G z = (z - w_i)⁻¹ • D.Q z := by
    rw [D.hG_eq, dslope_of_ne D.Q hne, slope_def_module, D.hQ_wi, sub_zero]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hpi_val, hpj_val, hG_slope, smul_smul, D.hQ_eq z, cauchyKernel, cauchyKernel, hgz_slope]
  have h1 : -(((Real.pi : ℂ) * (z - w_i))⁻¹) • B =
      -(((Real.pi : ℂ)⁻¹ * (z - w_i)⁻¹)) • B := by
    congr 1; field_simp [hpi_ne, sub_ne_zero.mpr hne]
  have h2 : -((deriv g z * ((Real.pi : ℂ) * ((z - w_i) * D.H z))⁻¹)) • D.M z =
      -(((Real.pi : ℂ)⁻¹ * (z - w_i)⁻¹) * (deriv g z / D.H z)) • D.M z := by
    congr 1; field_simp [hpi_ne, sub_ne_zero.mpr hne, D.hU₀_ne z hzU]
  rw [h1, h2, smul_sub, smul_smul, neg_smul, neg_smul]
  abel

private lemma overlap_q_hol_near {i j : ι} {s₀ : S} {B : EndV}
    (D : OverlapSetup e A i j s₀ B) (k : ι) {z : ℂ}
    (hz : z ∈ (e.chart k).target) (hzs₀ : (e.chart k).symm z = s₀) :
    let p_i : ℂ → EndV := fun t =>
      if t = e.chart i s₀ then 0 else (-D.φ_i t * cauchyKernel (t - e.chart i s₀)) • B
    let p_j : ℂ → EndV := fun u =>
      if u = e.chart j s₀ then 0 else (-D.φ_j u * cauchyKernel (u - e.chart j s₀)) • myTransport A i j s₀ B
    let q_ext : ℂ → EndV := fun t =>
      if t ∈ (e.chart k).target ∧ (e.chart k).symm t = s₀ then
        J k i s₀ 1 • myTransport A i k s₀ ((Real.pi : ℂ)⁻¹ • D.G (e.chart i s₀))
      else pushOne e A i p_i k t - pushOne e A j p_j k t
    ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ q_ext u := by
  intro p_i p_j q_ext
  have hsk : s₀ ∈ O k := by
    rw [← hzs₀]; change _ ∈ (O k : Set S); rw [← e.source]; exact (e.chart k).map_target hz
  let h := coord' e i k
  have hzh : z ∈ h.source := by
    refine ⟨hz, ?_⟩
    change (e.chart k).symm z ∈ (e.chart i).source
    rw [hzs₀]
    exact e.mem D.hi
  have hhz : h z = e.chart i s₀ := by simp [h, coord', hzs₀]
  have hcont_h : ContinuousAt h z := (coord'_diff e i k).continuousOn.continuousAt (h.open_source.mem_nhds hzh)
  have h_diff_fn : ∀ u ∈ h.source, h u ∈ D.U₀ → DifferentiableAt ℂ (fun t =>
      deriv h t • gauge' e A i k t ((Real.pi : ℂ)⁻¹ • D.G (h t))) u := by
    intro u hu huh
    have hc := (coord'_diff e i k).analyticOnNhd h.open_source u hu
    have hg' := (gauge'_diff e A i k).differentiableAt (h.open_source.mem_nhds hu)
    have hG' := (D.hG_diff.differentiableAt (D.hU₀.mem_nhds huh)).comp u hc.differentiableAt
    exact hc.deriv.differentiableAt.smul (hg'.clm_apply (hG'.const_smul (Real.pi : ℂ)⁻¹))
  have h_eq_nhds : q_ext =ᶠ[𝓝 z] fun u =>
      deriv h u • gauge' e A i k u ((Real.pi : ℂ)⁻¹ • D.G (h u)) := by
    filter_upwards [(e.chart k).open_target.mem_nhds hz, h.open_source.mem_nhds hzh,
      hcont_h.preimage_mem_nhds (by rw [hhz]; exact overlap_singular_diff e A D)] with u huk huh hu_diff
    by_cases hus : (e.chart k).symm u = s₀
    · dsimp only [q_ext]; rw [if_pos ⟨huk, hus⟩]
      have hdu : deriv h u = J k i s₀ 1 := by
        have hch := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (e.change k i s₀ hsk D.hi)
        rw [fderiv_apply_one_eq_deriv] at hch
        have hu_eq : u = e.chart k s₀ := by rw [← hus, (e.chart k).right_inv huk]
        rw [hu_eq]; exact hch.symm
      rw [hdu]; simp [gauge', hus, h, coord']
    · dsimp only [q_ext]; rw [if_neg (fun hm => hus hm.2)]
      have hu_s : (e.chart k).symm u ∈ O k := by
        change _ ∈ (O k : Set S); rw [← e.source]; exact (e.chart k).map_target huk
      have hu_i : (e.chart k).symm u ∈ O i := by
        change _ ∈ (O i : Set S); rw [← e.source]; exact huh.2
      have hne_wi : h u ≠ e.chart i s₀ := fun heq =>
        hus ((e.chart i).injOn (e.mem hu_i) (e.mem D.hi) heq)
      have hku : u = e.chart k ((e.chart k).symm u) := ((e.chart k).right_inv huk).symm
      have h_over_i : pushOne e A i p_i k u =
          J k i ((e.chart k).symm u) 1 •
            myTransport A i k ((e.chart k).symm u) (pushOne e A i p_i i (h u)) := by
        conv_lhs => rw [hku]
        rw [pushOne_eq_myPushBy, myPushBy_overlap e A id (fun _ _ => rfl) i p_i k i hu_s hu_i]
        rfl
      have h_over_j : pushOne e A j p_j k u =
          J k i ((e.chart k).symm u) 1 •
            myTransport A i k ((e.chart k).symm u) (pushOne e A j p_j i (h u)) := by
        conv_lhs => rw [hku]
        rw [pushOne_eq_myPushBy, myPushBy_overlap e A id (fun _ _ => rfl) j p_j k i hu_s hu_i]
        rfl
      rw [h_over_i, h_over_j, ← smul_sub, ← map_sub, hu_diff hne_wi]
      have hdu : deriv h u = J k i ((e.chart k).symm u) 1 := by
        have hch := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (e.change k i ((e.chart k).symm u) hu_s hu_i)
        rw [fderiv_apply_one_eq_deriv, (e.chart k).right_inv huk] at hch
        exact hch.symm
      rw [hdu]; rfl
  filter_upwards [h_eq_nhds.eventuallyEq_nhds, h.open_source.mem_nhds hzh,
    hcont_h.preimage_mem_nhds (by rw [hhz]; exact D.hU₀.mem_nhds D.hw_i_U₀)] with u hu_ev hu_src hu_U₀
  exact (h_diff_fn u hu_src hu_U₀).congr_of_eventuallyEq hu_ev

theorem pole_overlap_exact {i j : ι} {s₀ : S} (hi : s₀ ∈ O i) (hj : s₀ ∈ O j) (B : EndV) :
    ∃ (φ_i : ℂ → ℂ) (hφi : ContDiff ℝ ∞ φ_i) (hcφi : HasCompactSupport φ_i)
      (htφi : tsupport φ_i ⊆ (e.chart i).target) (hw_i : ∀ᶠ z in 𝓝 (e.chart i s₀), φ_i z = 1)
      (φ_j : ℂ → ℂ) (hφj : ContDiff ℝ ∞ φ_j) (hcφj : HasCompactSupport φ_j)
      (htφj : tsupport φ_j ⊆ (e.chart j).target) (hw_j : ∀ᶠ u in 𝓝 (e.chart j s₀), φ_j u = 1),
      ExactDensity e A
        (push e A i (fun u => pole φ_i (e.chart i s₀) u • B) -
         push e A j (fun u => pole φ_j (e.chart j s₀) u • myTransport A i j s₀ B)) := by
  let D := buildOverlapSetup e A hi hj B
  refine ⟨D.φ_i, D.hφi, D.hcφi, D.hts_φi_tgt, D.hφi_nhds,
    D.φ_j, D.hφj, D.hcφj, D.hts_φj_tgt, D.hφj_nhds, ?_⟩
  let B' := myTransport A i j s₀ B
  let p_i : ℂ → EndV := fun z =>
    if z = e.chart i s₀ then 0 else (-D.φ_i z * cauchyKernel (z - e.chart i s₀)) • B
  let p_j : ℂ → EndV := fun u =>
    if u = e.chart j s₀ then 0 else (-D.φ_j u * cauchyKernel (u - e.chart j s₀)) • B'
  have hp_i_supp : ∀ z ∉ D.L_i, p_i z = 0 := fun z hz => by
    dsimp only [p_i]; split_ifs <;> simp [D.hφi_zero z hz]
  have hp_j_supp : ∀ u ∉ D.L_j, p_j u = 0 := fun u hu => by
    dsimp only [p_j]; split_ifs <;> simp [D.hφj_zero u hu]
  have hp_i_sm : ∀ z, z ≠ e.chart i s₀ → ContDiffAt ℝ ∞ p_i z := fun z hz => by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsm_k : ContDiffAt ℝ ∞ (fun t : ℂ => cauchyKernel (t - e.chart i s₀)) z := by
      unfold cauchyKernel
      exact ((contDiffAt_const (c := (Real.pi : ℂ))).mul (contDiffAt_id.sub contDiffAt_const)).inv
        (mul_ne_zero hpi (sub_ne_zero.mpr hz))
    have h_away : p_i =ᶠ[𝓝 z] fun t => (-D.φ_i t * cauchyKernel (t - e.chart i s₀)) • B :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ ht => if_neg ht
    exact ((D.hφi.contDiffAt.neg.mul hsm_k).smul contDiffAt_const).congr_of_eventuallyEq h_away
  have hp_j_sm : ∀ u, u ≠ e.chart j s₀ → ContDiffAt ℝ ∞ p_j u := fun u hu => by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsm_k : ContDiffAt ℝ ∞ (fun t : ℂ => cauchyKernel (t - e.chart j s₀)) u := by
      unfold cauchyKernel
      exact ((contDiffAt_const (c := (Real.pi : ℂ))).mul (contDiffAt_id.sub contDiffAt_const)).inv
        (mul_ne_zero hpi (sub_ne_zero.mpr hu))
    have h_away : p_j =ᶠ[𝓝 u] fun t => (-D.φ_j t * cauchyKernel (t - e.chart j s₀)) • B' :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hu) fun _ ht => if_neg ht
    exact ((D.hφj.contDiffAt.neg.mul hsm_k).smul contDiffAt_const).congr_of_eventuallyEq h_away
  let q_ext : ι → ℂ → EndV := fun k z =>
    if z ∈ (e.chart k).target ∧ (e.chart k).symm z = s₀ then
      J k i s₀ 1 • myTransport A i k s₀ ((Real.pi : ℂ)⁻¹ • D.G (e.chart i s₀))
    else pushOne e A i p_i k z - pushOne e A j p_j k z
  have hLi_tgt : D.L_i ⊆ (e.chart i).target := (D.hLi_U₀.trans D.hU₀_src).trans fun _ hm => hm.1
  have hLj_tgt : D.L_j ⊆ (e.chart j).target := D.hLj_tgt.trans fun _ hm => hm.1
  have hq_smooth : ∀ k, ContDiffOn ℝ ∞ (q_ext k) (e.chart k).target := fun k z hz => by
    by_cases hzs₀ : (e.chart k).symm z = s₀
    · exact ((Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (overlap_q_hol_near e A D k hz hzs₀)).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
    · have h_open : {u ∈ (e.chart k).target | (e.chart k).symm u ≠ s₀} ∈ 𝓝 z :=
        Filter.inter_mem ((e.chart k).open_target.mem_nhds hz)
          (((e.chart k).continuousAt_symm hz).preimage_mem_nhds (isOpen_ne.mem_nhds hzs₀))
      have heq_away : q_ext k =ᶠ[𝓝 z] fun u => pushOne e A i p_i k u - pushOne e A j p_j k u :=
        Filter.eventually_of_mem h_open fun _ ⟨_, hu⟩ => if_neg (fun hm => hu hm.2)
      have hsm_i : ContDiffAt ℝ ∞ (pushOne e A i p_i k) z := by
        rw [show pushOne e A i p_i k = myPushBy e A id i p_i k from rfl]
        exact myPushBy_smoothAt e A id contDiff_id i p_i D.hLi hLi_tgt hp_i_supp k hz
          fun hi' => hp_i_sm _ fun he => hzs₀ ((e.chart i).injOn (e.mem hi') (e.mem hi) he)
      have hsm_j : ContDiffAt ℝ ∞ (pushOne e A j p_j k) z := by
        rw [show pushOne e A j p_j k = myPushBy e A id j p_j k from rfl]
        exact myPushBy_smoothAt e A id contDiff_id j p_j D.hLj hLj_tgt hp_j_supp k hz
          fun hj' => hp_j_sm _ fun he => hzs₀ ((e.chart j).injOn (e.mem hj') (e.mem hj) he)
      exact ((hsm_i.sub hsm_j).congr_of_eventuallyEq heq_away).contDiffWithinAt
  refine ⟨q_ext, hq_smooth, ?_, ?_⟩
  · intro k l s hk' hl'
    by_cases hs₀ : s = s₀
    · subst hs₀
      have htk := (e.chart k).map_source (e.mem hk')
      have htl := (e.chart l).map_source (e.mem hl')
      dsimp only [q_ext]
      rw [if_pos ⟨htk, (e.chart k).left_inv (e.mem hk')⟩,
          if_pos ⟨htl, (e.chart l).left_inv (e.mem hl')⟩,
          jac_mul' e i k l hi hk' hl', mul_smul]
      congr 1; ext v₀
      simp [myTransport, A.cocycle i l k s hi hl' hk', A.cocycle k l i s hk' hl' hi]
    · dsimp only [q_ext]
      rw [if_neg (fun hm => hs₀ ((e.chart k).left_inv (e.mem hk') ▸ hm.2)),
          if_neg (fun hm => hs₀ ((e.chart l).left_inv (e.mem hl') ▸ hm.2))]
      simp only [pushOne_eq_myPushBy, myPushBy_overlap e A id (fun _ _ => rfl) i p_i k l hk' hl',
        myPushBy_overlap e A id (fun _ _ => rfl) j p_j k l hk' hl', id_eq]
      ext v₀
      simp only [ContinuousLinearMap.sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        map_sub, map_smul, smul_sub]
  · intro k z hz
    by_cases hzs₀ : (e.chart k).symm z = s₀
    · have hsk : s₀ ∈ O k := by
        rw [← hzs₀]; change _ ∈ (O k : Set S); rw [← e.source]; exact (e.chart k).map_target hz
      have hzx : z = e.chart k s₀ := by rw [← hzs₀, (e.chart k).right_inv hz]
      have hhol_at : DifferentiableAt ℂ (q_ext k) z :=
        (overlap_q_hol_near e A D k hz hzs₀).self_of_nhds
      rw [dbar_eq_zero_of_differentiableAt hhol_at]
      change 0 = push e A i (fun u => pole D.φ_i (e.chart i s₀) u • B) k z -
        push e A j (fun u => pole D.φ_j (e.chart j s₀) u • B') k z
      rw [hzx, push_chart e A i _ k hi hsk, push_chart e A j _ k hj hsk]
      have hp1 : pole D.φ_i (e.chart i s₀) (e.chart i s₀) = 0 := (pole_zero D.hφi_nhds).eq_of_nhds
      have hp2 : pole D.φ_j (e.chart j s₀) (e.chart j s₀) = 0 := (pole_zero D.hφj_nhds).eq_of_nhds
      simp [hp1, hp2]
    · have h_open : {u ∈ (e.chart k).target | (e.chart k).symm u ≠ s₀} ∈ 𝓝 z :=
        Filter.inter_mem ((e.chart k).open_target.mem_nhds hz)
          (((e.chart k).continuousAt_symm hz).preimage_mem_nhds (isOpen_ne.mem_nhds hzs₀))
      have heq_away : q_ext k =ᶠ[𝓝 z] fun u => pushOne e A i p_i k u - pushOne e A j p_j k u :=
        Filter.eventually_of_mem h_open fun _ ⟨_, hu⟩ => if_neg (fun hm => hu hm.2)
      have hsm_i : ContDiffAt ℝ ∞ (pushOne e A i p_i k) z := by
        rw [show pushOne e A i p_i k = myPushBy e A id i p_i k from rfl]
        exact myPushBy_smoothAt e A id contDiff_id i p_i D.hLi hLi_tgt hp_i_supp k hz
          fun hi' => hp_i_sm _ fun he => hzs₀ ((e.chart i).injOn (e.mem hi') (e.mem hi) he)
      have hsm_j : ContDiffAt ℝ ∞ (pushOne e A j p_j k) z := by
        rw [show pushOne e A j p_j k = myPushBy e A id j p_j k from rfl]
        exact myPushBy_smoothAt e A id contDiff_id j p_j D.hLj hLj_tgt hp_j_supp k hz
          fun hj' => hp_j_sm _ fun he => hzs₀ ((e.chart j).injOn (e.mem hj') (e.mem hj) he)
      rw [dbar_congr_germ heq_away]
      change dbar (pushOne e A i p_i k - pushOne e A j p_j k) z 1 = _
      rw [dbar_sub_fn (hsm_i.differentiableAt (by simp)) (hsm_j.differentiableAt (by simp))]
      have hd_i : dbar (pushOne e A i p_i k) z 1 =
          push e A i (fun u => pole D.φ_i (e.chart i s₀) u • B) k z :=
        dbar_pushOne_singular e A i D.hφi D.hLi hLi_tgt hi rfl B
          (fun _ => rfl) hp_i_supp hp_i_sm k hz hzs₀
      have hd_j : dbar (pushOne e A j p_j k) z 1 =
          push e A j (fun u => pole D.φ_j (e.chart j s₀) u • B') k z :=
        dbar_pushOne_singular e A j D.hφj D.hLj hLj_tgt hj rfl B'
          (fun _ => rfl) hp_j_supp hp_j_sm k hz hzs₀
      rw [hd_i, hd_j]; rfl

end CutoffAndOverlap

end ComplexFiberBundle.Cohomology.SerreDuality
