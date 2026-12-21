import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuIdentity
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HermitianWeightedSquare
open scoped ComplexOrder
open Matrix

noncomputable section
open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {E : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ



local instance matrixTopologySS : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance matrixModuleSS : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule



variable {H R : Matrix (Fin n) (Fin n) ℂ} {ι : Type*} [Fintype ι]


private def q (R H A : Mat) : ℝ := (R * Aᴴ * H * A).trace.re

private theorem pair_self (hRH : R * H = 1) {A : Mat} (hA : Aᴴ * H = H * A) :
    pair A A = q R H A := by
  unfold pair q
  rw [mul_assoc R _ H,hA,← mul_assoc R,hRH,one_mul]

private theorem pair_skew (hRH : R * H = 1) {A : Mat} (hA : Aᴴ * H = -(H * A)) :
    pair A A = -q R H A := by
  unfold pair q
  rw [mul_assoc R _ H,hA,mul_neg,← mul_assoc R,hRH,one_mul,neg_mul,trace_neg,
    Complex.neg_re,neg_neg]

private theorem bracket_skew {A D : Mat} (ha : Aᴴ * H = H * A)
    (hd : Dᴴ * H = H * D) :
    (br A D)ᴴ * H = -(H * br A D) := by
  unfold br
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,sub_mul,mul_assoc,ha,
    mul_assoc _ _ H,hd,← mul_assoc,hd,← mul_assoc Aᴴ,ha]
  noncomm_ring

private theorem sum_pair (f : ι → Mat) (g : Mat) :
    (∑ i, pair g (f i)) = pair g (∑ i, f i) := by
  unfold pair
  rw [Finset.mul_sum,trace_sum,Complex.re_sum]

private theorem sum_pair_prim (f : ι → Mat) (hf : (∑ i, f i) = 0) :
    (∑ i, ∑ j, pair (f i) (f j)) = 0 := by
  simp only [sum_pair f,hf]
  simp [pair]

private def sqTerms (R H A P Q S : Mat) :=
  2 * (q R H A + q R H P) + (q R H Q + q R H S) / 2

private theorem sqTerms_pos (hr : R.PosDef) (hh : H.PosDef) (A P Q S : Mat) :
    0 ≤ sqTerms R H A P Q S ∧
    (sqTerms R H A P Q S = 0 → A = 0 ∧ Q = 0 ∧ S = 0) := by
  have h (D : Mat) : 0 ≤ q R H D := weightedSquare_nonneg hr hh D
  have h' (D : Mat) : q R H D = 0 → D = 0 := (weightedSquare_eq_zero hr hh D).mp
  unfold sqTerms
  constructor
  · linarith only [h A,h P,h Q,h S]
  · intro he
    exact ⟨h' A (by linarith [h A,h P,h Q,h S]),h' Q (by linarith [h A,h P,h Q,h S]),
      h' S (by linarith [h A,h P,h Q,h S])⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x : E}

def realPart (J : E →L[ℝ] E) (L : E →L[ℝ] Mat) (u v : E) :=
  br (L u) (L v) - br (L (J u)) (L (J v))

def imagPart (J : E →L[ℝ] E) (L : E →L[ℝ] Mat) (u v : E) :=
  br (L u) (L (J v)) + br (L (J u)) (L v)

def Vanishing (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v : E) : Prop :=
  T J B x u v = 0 ∧ realPart J (B x) u v = 0 ∧ imagPart J (B x) u v = 0

theorem vanishing_flip {J : E →L[ℝ] E} {u v : E}
    (h : Vanishing J B x u v) : Vanishing J B x v u := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨by rw [T_flip J B x u v,h₁,neg_zero],?_,?_⟩
  · unfold realPart
    rw [br_flip (B x u) (B x v),br_flip (B x (J u)) (B x (J v)),← neg_sub']
    exact neg_eq_zero.mpr h₂
  · unfold imagPart
    rw [br_flip (B x (J u)) (B x v),br_flip (B x u) (B x (J v)),add_comm,← neg_add]
    exact neg_eq_zero.mpr h₃

theorem vanishing_add {J : E →L[ℝ] E} {u v w : E}
    (h : Vanishing J B x u w) (h' : Vanishing J B x v w) :
    Vanishing J B x (u+v) w := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨ha',hb',hc'⟩ := h'
  refine ⟨by rw [T_add,ha,ha',zero_add],?_,?_⟩
  · unfold realPart at *
    simp only [map_add,br_add]
    rw [sub_eq_zero.mp hb,sub_eq_zero.mp hb',sub_self]
  · unfold imagPart at *
    simp only [map_add,br_add]
    rw [add_add_add_comm,hc,hc',zero_add]

theorem vanishing_smul {J : E →L[ℝ] E} {u v : E} (r : ℝ)
    (h : Vanishing J B x u v) : Vanishing J B x (r • u) v := by
  obtain ⟨ha,hb,hc⟩ := h
  refine ⟨by rw [T_smul,ha,smul_zero],?_,?_⟩
  · unfold realPart at *
    rw [map_smul,map_smul,map_smul,br_smul,br_smul,← smul_sub,hb,smul_zero]
  · unfold imagPart at *
    rw [map_smul,map_smul,map_smul,br_smul,br_smul,← smul_add,hc,smul_zero]

theorem vanishing_span {J : E →L[ℝ] E} {e : ι → E}
    (hspan : ∀ u : E, ∃ c : ι → ℝ, (∑ i, c i • e i) = u)
    (h : ∀ i j, Vanishing J B x (e i) (e j)) : ∀ u v, Vanishing J B x u v := by
  classical
  have step (u v : E) (h' : ∀ i, Vanishing J B x (e i) v) : Vanishing J B x u v := by
    obtain ⟨c,rfl⟩ := hspan u
    suffices hh : ∀ s : Finset ι, Vanishing J B x (∑ i ∈ s, c i • e i) v from hh _
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Vanishing,T,U,realPart,imagPart,br]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact vanishing_add (vanishing_smul (c i) (h' i)) ih
  intro u v
  exact step u v fun i => vanishing_flip (step v (e i) fun j => vanishing_flip (h i j))


/-- The local sign and equality statement for the trace of the Siu
identity in a frame. No dependence on the frame away from x enters. -/
theorem siuSign (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (hB : ContDiffAt ℝ ∞ B x) (hmc : FlatAt B x)
    (hr : R.PosDef) (hh : H.PosDef) (hRH : R * H = 1)
    (hsa : ∀ u, (B x u)ᴴ * H = H * B x u)
    (ht : ∀ u v, (T J B x u v)ᴴ * H = H * T J B x u v)
    (e : ι → E) (hspan : ∀ u : E, ∃ c : ι → ℝ, (∑ i, c i • e i) = u)
    (hprim : (∑ i, T J B x (e i) (J (e i))) = 0) :
    let S := ∑ i, ∑ j, dC J B x (e i) (J (e i)) (e j) (J (e j))
    S ≤ 0 ∧ (S = 0 → ∀ u v, Vanishing J B x u v) := by
  let cost (u v : E) := sqTerms R H (T J B x u v) (T J B x u (J v))
    (realPart J (B x) u v) (imagPart J (B x) u v)
  have hc (u v : E) : 0 ≤ cost u v ∧ (cost u v = 0 → Vanishing J B x u v) :=
    sqTerms_pos hr hh _ _ _ _
  have he (u v : E) : dC J B x u (J u) v (J v) =
      2 * pair (T J B x u (J u)) (T J B x v (J v)) - cost u v := by
    have h₁ : (realPart J (B x) u v)ᴴ * H = -(H * realPart J (B x) u v) := by
      unfold realPart
      rw [conjTranspose_sub,sub_mul,bracket_skew (hsa u) (hsa v),
        bracket_skew (hsa (J u)) (hsa (J v)),mul_sub,neg_sub']
    have h₂ : (imagPart J (B x) u v)ᴴ * H = -(H * imagPart J (B x) u v) := by
      unfold imagPart
      rw [conjTranspose_add,add_mul,bracket_skew (hsa u) (hsa (J v)),
        bracket_skew (hsa (J u)) (hsa v),mul_add,neg_add]
    unfold realPart at h₁
    unfold imagPart at h₂
    rw [siuIdentity J hJ hB hmc]
    simp only [pair_self hRH (ht u v),pair_self hRH (ht u (J v)),pair_skew hRH h₁,
      pair_skew hRH h₂,cost,sqTerms,realPart,imagPart]
    ring
  have hsum : (∑ i, ∑ j, dC J B x (e i) (J (e i)) (e j) (J (e j))) =
      -(∑ i, ∑ j, cost (e i) (e j)) := by
    simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [sum_pair_prim (fun i => T J B x (e i) (J (e i))) hprim,mul_zero,zero_sub]
  have hnn (i : ι) : 0 ≤ ∑ j, cost (e i) (e j) :=
    Finset.sum_nonneg fun _ _ => (hc _ _).1
  dsimp only
  rw [hsum]
  refine ⟨neg_nonpos.mpr (Finset.sum_nonneg fun i _ => hnn i),?_⟩
  intro hz
  apply vanishing_span hspan
  intro i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp
    (neg_eq_zero.mp hz) i (Finset.mem_univ _)
  exact (hc _ _).2 ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hc (e i) (e j)).1)).mp
    hi j (Finset.mem_univ _))

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
