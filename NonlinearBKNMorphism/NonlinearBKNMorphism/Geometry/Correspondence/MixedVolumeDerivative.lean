import NonlinearBKNMorphism.Cohomology.Transgression.ExactTransgression

/-!
# Differentiating the vertical volume in a horizontal direction

Restrict the two-form to one horizontal line and the vertical
subspace. Mixed closedness gives closedness on that subspace at
the point, so every exterior power is closed there. For a weighted
top power, only the horizontal derivative of the weight remains.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling Coupling.Global
open scoped ContDiff Manifold

variable {E B W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

private theorem weighted_derivative {r : E → ℝ} {σ : E → E [⋀^Fin k]→L[ℝ] ℝ}
    {x : E} (hr : DifferentiableAt ℝ r x) (hs : DifferentiableAt ℝ σ x)
    (v : Fin (k+1) → E) (hzero : ∀ i : Fin k, σ x (v ∘ i.succ.succAbove) = 0)
    (hclosed : extDeriv σ x v = 0) :
    extDeriv (fun y => r y • σ y) x v =
      fderiv ℝ r x (v 0) * σ x (v ∘ (0 : Fin (k+1)).succAbove) := by
  have formula {τ : E → E [⋀^Fin k]→L[ℝ] ℝ} (ht : DifferentiableAt ℝ τ x) :
      extDeriv τ x v = ∑ i : Fin (k+1), (-1 : ℝ) ^ (i : ℕ) *
        fderiv ℝ (fun y => τ y (v ∘ i.succAbove)) x (v i) := by
    rw [extDeriv_apply ht]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  have h (i : Fin (k+1)) :
      (-1 : ℝ) ^ (i : ℕ) * fderiv ℝ (fun y => (r y • σ y) (v ∘ i.succAbove)) x (v i) =
      (-1 : ℝ) ^ (i : ℕ) * (fderiv ℝ r x (v i) * σ x (v ∘ i.succAbove)) +
      r x * ((-1 : ℝ) ^ (i : ℕ) *
        fderiv ℝ (fun y => σ y (v ∘ i.succAbove)) x (v i)) := by
    have hh : DifferentiableAt ℝ (fun y => σ y (v ∘ i.succAbove)) x :=
      (ContinuousAlternatingMap.apply ℝ E ℝ (v ∘ i.succAbove)).differentiableAt.comp x hs
    simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    rw [fderiv_fun_mul hr hh]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  rw [formula (τ := fun y => r y • σ y) (hr.smul hs)]
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← formula hs,hclosed,mul_zero,add_zero,
    Fin.sum_univ_succ]
  simp [hzero]

local notation "M" => B × W
local notation "L" => ℝ × W

private def tube (h : M) : L →L[ℝ] M :=
  (ContinuousLinearMap.fst ℝ ℝ W).smulRight h +
    (ContinuousLinearMap.inr ℝ B W).comp (ContinuousLinearMap.snd ℝ ℝ W)

private theorem tube_apply (h : M) (x : L) : tube h x = x.1 • h + (0,x.2) := rfl

private theorem triple_zero (A : M [⋀^Fin 3]→L[ℝ] ℝ) (h : M)
    (ha : ∀ (u : M) (v w : W), A ![u,(0,v),(0,w)] = 0) :
    A.compContinuousLinearMap (tube h) = 0 := by
  let D := A.toAlternatingMap
  have rot (u v w : M) : D ![u,v,w] = D ![v,w,u] := by
    have r (a b c : M) : D ![b,a,c] = -D ![a,b,c] := by
      rw [← D.map_swap ![a,b,c] (i := 0) (j := 1) (by decide)]
      congr 1
      funext i
      fin_cases i <;> rfl
    have t : D ![v,w,u] = -D ![v,u,w] := by
      rw [← D.map_swap ![v,u,w] (i := 1) (j := 2) (by decide)]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [t,r]
  have hh (a b : M) : D ![a,a,b] = 0 :=
    D.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hs (u : M) (v w : W) : D ![u,(0,v),(0,w)] = 0 := ha _ _ _
  have expand (x : L) (v w : M) :
      D ![tube h x,v,w] = x.1 * D ![h,v,w] + D ![(0,x.2),v,w] := by
    rw [tube_apply,D.map_vecCons_add,D.map_vecCons_smul,smul_eq_mul]
  have he (x y z : L) : D ![tube h x,tube h y,tube h z] = 0 := by
    rw [expand,rot h,rot (0,x.2)]
    simp only [expand,rot h (tube h z),rot (0,y.2) (tube h z)]
    simp only [hh,hs]
    simp only [show ∀ v : W, D ![(0,v),h,h] = 0 from fun v => (rot _ _ _).trans (hh _ _),
      show ∀ v : W, D ![h,(0,v),h] = 0 from fun v => (rot _ _ _).symm.trans (hh _ _),
      show ∀ v w : W, D ![(0,v),(0,w),h] = 0 from fun v w => (rot _ _ _).symm.trans (hs _ _ _),
      show ∀ v w : W, D ![(0,v),h,(0,w)] = 0 from fun v w => (rot _ _ _).trans (hs _ _ _),
      mul_zero,add_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show tube h ∘ v = ![tube h (v 0),tube h (v 1),tube h (v 2)] by
      funext i; fin_cases i <;> rfl]
  exact he _ _ _

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ W]

private theorem mixed_power {O : M → TwoForm M} {x : M}
    (ho : ContDiffAt ℝ ∞ O x) (h : M)
    (hc : ∀ (u : M) (v w : W), extDeriv O x ![u,(0,v),(0,w)] = 0)
    (e : Fin (2*k) → W) :
    extDeriv (fun y => exteriorPower k (O y)) x (Fin.cons h fun i => (0,e i)) = 0 := by
  let p : L → M := fun v => x + tube h v
  have hp : ContDiffAt ℝ ∞ p 0 := contDiffAt_const.add (tube h).contDiff.contDiffAt
  have h₀ : p 0 = x := by simp [p]
  have dh (v : L) : fderiv ℝ p v = tube h := by
    exact ((tube h).hasFDerivAt.const_add x).fderiv
  have hpull {m : ℕ} (A : M → M [⋀^Fin m]→L[ℝ] ℝ) (ha : ContDiffAt ℝ ∞ A x) :
      extDeriv (fun v => (A (p v)).compContinuousLinearMap (tube h)) 0 =
        (extDeriv A x).compContinuousLinearMap (tube h) := by
    have a : DifferentiableAt ℝ A (p 0) := by rw [h₀]; exact ha.differentiableAt (by simp)
    have d := extDeriv_pullback a hp (by simp)
    simp only [dh,h₀] at d
    exact d
  have ha : DifferentiableAt ℝ (fun v => (O (p v)).compContinuousLinearMap (tube h)) 0 := by
    have hd : DifferentiableAt ℝ O (p 0) := by rw [h₀]; exact ho.differentiableAt (by simp)
    let q : (TwoForm M) →L[ℝ] TwoForm L := ContinuousAlternatingMap.compContinuousLinearMapCLM (tube h)
    exact q.differentiableAt.comp 0 (hd.comp 0 (hp.differentiableAt (by simp)))
  have hc' := extDeriv_exteriorPower_eq_zero ha
    ((hpull O ho).trans (triple_zero _ h hc)) k
  simp only [exteriorPower_comp] at hc'
  rw [hpull _ (contDiffAt_exteriorPower ho k)] at hc'
  let v : Fin (2*k+1) → L := Fin.cons (1,0) (fun i => (0,e i))
  have hv : tube h ∘ v = Fin.cons h (fun i => (0,e i)) := by
    funext i
    cases i using Fin.cases <;> simp [v,tube_apply]
  rw [← hv,← ContinuousAlternatingMap.compContinuousLinearMap_apply,hc']
  rfl

open Graphs.Hamiltonian

/-- One horizontal and all vertical slots of the weighted vertical power. -/
theorem mixed_weighted_power {O : M → TwoForm M} {x : M}
    (ho : ContDiffAt ℝ ∞ O x) (h : M)
    (hc : ∀ (u : M) (v w : W), extDeriv O x ![u,(0,v),(0,w)] = 0)
    (hh : ∀ v : W, O x ![h,(0,v)] = 0)
    {r : M → ℝ} (hr : DifferentiableAt ℝ r x) (e : Fin (2*k) → W) :
    extDeriv (fun y => r y • exteriorPower k (O y)) x (Fin.cons h fun i => (0,e i)) =
      fderiv ℝ r x h * exteriorPower k (O x) (fun i => (0,e i)) := by
  let P := tube h
  let Q := tube (0 : M)
  have hQ : (O x).compContinuousLinearMap P = (O x).compContinuousLinearMap Q := by
    apply ContinuousAlternatingMap.ext
    intro z
    have he (A : L →L[ℝ] M) : (O x).compContinuousLinearMap A z =
        bilinear (O x) (A (z 0)) (A (z 1)) := by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      change O x (A ∘ z) = O x ![A (z 0),A (z 1)]
      congr 1
      funext i
      fin_cases i <;> rfl
    have ht : bilinear (O x) h h = 0 :=
      (O x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have ha (a : W) : bilinear (O x) h (0,a) = 0 := hh a
    have hb (a : W) : bilinear (O x) (0,a) h = 0 := by
      change O x ![(0,a),h] = 0
      rw [swap_two,hh,neg_zero]
    simp only [he,P,Q,tube_apply,smul_zero,zero_add,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,ht,ha,hb]
  let v : Fin (2*k+1) → L := Fin.cons (1,0) (fun i => (0,e i))
  let u : Fin (2*k+1) → M := Fin.cons h (fun i => (0,e i))
  have hp : P ∘ v = u := by
    funext i
    cases i using Fin.cases <;> simp [u,v,P,tube_apply]
  have hz (i : Fin (2*k)) : exteriorPower k (O x) (u ∘ i.succ.succAbove) = 0 := by
    rw [← hp,Function.comp_assoc,← ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ← exteriorPower_comp,hQ,exteriorPower_comp,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have nz : 0 < 2*k := Nat.zero_lt_of_lt i.isLt
    let j : Fin (2*k) := ⟨0,nz⟩
    have hj : i.succ.succAbove j = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [j])]; rfl
    apply ContinuousAlternatingMap.map_coord_zero _ j
    simp [Q,tube_apply,v,hj]
  have eq : u ∘ (0 : Fin (2*k+1)).succAbove = fun i => (0,e i) := by
    funext i
    simp [u]
  have w := weighted_derivative hr ((contDiffAt_exteriorPower ho k).differentiableAt (by simp))
    u hz (mixed_power ho h hc e)
  rw [eq] at w
  exact w

end NonlinearBKNMorphism.Bochner
