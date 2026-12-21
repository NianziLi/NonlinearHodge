import NonlinearBKNMorphism.Examples.Subfibrations.HiggsCurve
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp

/-!
# The harmonic metric in Example 4.22

The sole correspondence input is existence and uniqueness up to scale
for stable degree-zero Higgs fields on the rank-two bundle. In holomorphic
frames the Chern coefficient A satisfies H A = ∂H and the coefficient P of
the adjoint satisfies H P = θᴴ H. The coefficient of dz ∧ dż in the
curvature is −∂̄A. Conjugation by the sign of the grading gives a second
solution. The two scalar equations and failure of flatness follow from
the matrix equations in the resulting orthogonal splitting.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve
open Filter Set Matrix Complex
open scoped Matrix Topology ComplexConjugate ContDiff

variable {S ι : Type*} [TopologicalSpace S]

namespace Bundle

def diff (t : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  (fderiv ℝ f z 1 + t * fderiv ℝ f z I) / 2

def dM (t : ℂ) (f : ℂ → M) (z : ℂ) : M :=
  fun a b => diff t (fun w => f w a b) z

/-- The pointwise positivity test for a Hermitian matrix. -/
def Positive (H : M) : Prop :=
  ∀ v : V, v ≠ 0 →
    0 < (conj (v 0) * (H *ᵥ v) 0 + conj (v 1) * (H *ᵥ v) 1).re

structure Metric (E : Bundle S ι) (H : Field ι) : Prop where
  hermitian : ∀ i z, z ∈ (E.e i).target → (H i z)ᴴ = H i z
  positive : ∀ i z, z ∈ (E.e i).target → Positive (H i z)
  smooth : ∀ i z, z ∈ (E.e i).target → ∀ a b, ContDiffAt ℝ ∞ (fun t => H i t a b) z
  change : ∀ i j x, x ∈ (E.e i).source → x ∈ (E.e j).source →
    H i (E.e i x) = (E.g i j x)ᴴ * H j (E.e j x) * E.g i j x

structure Equations (E : Bundle S ι) (θ H A P : Field ι) : Prop where
  chern : ∀ i z, z ∈ (E.e i).target → H i z * A i z = dM (-I) (H i) z
  adjoint : ∀ i z, z ∈ (E.e i).target → H i z * P i z = (θ i z)ᴴ * H i z
  hitchin : ∀ i z, z ∈ (E.e i).target →
    -dM I (A i) z + (θ i z * P i z - P i z * θ i z) = 0

def Harmonic (E : Bundle S ι) (θ H : Field ι) : Prop :=
  E.Metric H ∧ ∃ A P, E.Equations θ H A P

def Proportional (E : Bundle S ι) (H K : Field ι) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ i z, z ∈ (E.e i).target → K i z = (r : ℂ) • H i z

/-- The external correspondence theorem, stated for all holomorphic
Higgs fields on the bundle with the indicated degree function. -/
def Correspondence (E : Bundle S ι) (degree : Family S ι → ℤ) (total : ℤ) : Prop :=
  CompactSpace S → T2Space S → ConnectedSpace S →
  ∀ θ, E.Higgs θ → total = 0 → E.Stable degree total θ →
    ∃ H, E.Harmonic θ H ∧ ∀ K, E.Harmonic θ K → E.Proportional H K

variable {E : Bundle S ι} {H A P θ : Field ι}

private theorem pos₀ {h : M} (hp : Positive h) : 0 < (h 0 0).re := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hp ![1,0] (by simp)

private theorem pos₁ {h : M} (hp : Positive h) : 0 < (h 1 1).re := by
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hp ![0,1] (by simp)

private theorem nz₀ {h : M} (hp : Positive h) : h 0 0 ≠ 0 := by
  intro he
  simpa [he] using pos₀ hp

private theorem nz₁ {h : M} (hp : Positive h) : h 1 1 ≠ 0 := by
  intro he
  simpa [he] using pos₁ hp

/-- Conjugation by diag(1,−1) in the split frames. -/
def σ (h : M) : M := fun a b => if a = b then h a b else -h a b

def reflect (H : Field ι) : Field ι := fun i z => σ (H i z)


private theorem σ_mul (h k : M) : σ (h * k) = σ h * σ k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem σ_star (h : M) : σ hᴴ = (σ h)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ]

private theorem σ_sub (h k : M) : σ (h - k) = σ h - σ k := by
  ext i j
  by_cases e : i = j <;> simp [σ,e,sub_eq_add_neg,add_comm]

private theorem σ_diag {h : M} (h₁ : h 0 1 = 0) (h₂ : h 1 0 = 0) : σ h = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σ,h₁,h₂]

private theorem σ_pos {h : M} (hp : Positive h) : Positive (σ h) := by
  intro v hv
  have hn : ![v 0,-v 1] ≠ (0 : V) := by
    intro he
    apply hv
    funext i
    have h := congrFun he i
    fin_cases i <;> simpa using h
  have ht := hp _ hn
  let w : V := ![v 0,-v 1]
  have he : conj (v 0) * (σ h *ᵥ v) 0 + conj (v 1) * (σ h *ᵥ v) 1 =
      conj (w 0) * (h *ᵥ w) 0 + conj (w 1) * (h *ᵥ w) 1 := by
    simp [w,σ,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  rw [he]
  exact ht

private theorem σ_dM (t : ℂ) (f : ℂ → M) (z : ℂ) :
    σ (dM t f z) = dM t (fun w => σ (f w)) z := by
  ext i j
  by_cases e : i = j
  · simp [σ,dM,e]
  · simp [σ,dM,e,diff,fderiv_fun_neg]
    ring

theorem Metric.reflect (hm : E.Metric H) (h : E.Split) : E.Metric (reflect H) where
  hermitian i z hz := by
    unfold Bundle.reflect
    rw [← σ_star,hm.hermitian i z hz]
  positive i z hz := σ_pos (hm.positive i z hz)
  smooth i z hz a b := by
    by_cases e : a = b
    · simpa only [Bundle.reflect,σ,e,↓reduceIte] using hm.smooth i z hz a b
    · simpa only [Bundle.reflect,σ,e,↓reduceIte] using (hm.smooth i z hz a b).neg
  change i j x hi hj := by
    have hg := σ_diag (h i j x hi hj).1 (h i j x hi hj).2
    unfold Bundle.reflect
    rw [hm.change i j x hi hj, σ_mul, σ_mul, σ_star, hg]


namespace Arrow
variable (u : E.Arrow)

private theorem reflected_θ (i : ι) (z : ℂ) : σ (u.θ i z) = -u.θ i z := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [σ,θ]

/-- Conjugating the Chern connection and changing the sign of the
conjugated adjoint preserves the full Hitchin equation. -/
theorem reflected (he : E.Equations u.θ H A P) :
    E.Equations u.θ (reflect H) (reflect A) (-reflect P) where
  chern i z hz := by
    unfold reflect
    rw [← σ_mul,he.chern i z hz,σ_dM]
  adjoint i z hz := by
    change σ (H i z) * -σ (P i z) = _ * σ (H i z)
    rw [Matrix.mul_neg,← σ_mul,he.adjoint i z hz,σ_mul,σ_star,u.reflected_θ,
      Matrix.conjTranspose_neg,Matrix.neg_mul,neg_neg]
  hitchin i z hz := by
    have hh : dM I (A i) z = u.θ i z * P i z - P i z * u.θ i z :=
      neg_add_eq_zero.mp (he.hitchin i z hz)
    have hr := congrArg σ hh
    rw [σ_dM,σ_sub,σ_mul,σ_mul,u.reflected_θ,Matrix.neg_mul,Matrix.mul_neg] at hr
    change -dM I (fun t => σ (A i t)) z +
      (u.θ i z * -σ (P i z) - -σ (P i z) * u.θ i z) = 0
    rw [Matrix.mul_neg,Matrix.neg_mul,hr,neg_add_cancel]

def Diagonal (E : Bundle S ι) (H : Field ι) : Prop :=
  ∀ i z, z ∈ (E.e i).target → H i z 0 1 = 0 ∧ H i z 1 0 = 0

theorem diagonal (h : E.Split) (hh : E.Harmonic u.θ H)
    (hu : ∀ K, E.Harmonic u.θ K → E.Proportional H K) : Diagonal E H := by
  obtain ⟨hm,A,P,he⟩ := hh
  obtain ⟨r,_,hr⟩ := hu (reflect H) ⟨hm.reflect h,_,_,u.reflected he⟩
  intro i z hz
  have h₀ := congrArg (fun m : M => m 0 0) (hr i z hz)
  have hone : (r : ℂ) = 1 := (mul_eq_right₀ (nz₀ (hm.positive i z hz))).mp
    (by simpa [reflect,σ] using h₀.symm)
  have heq := hr i z hz
  rw [hone,one_smul] at heq
  constructor
  · simpa [reflect,σ,neg_eq_self] using congrArg (fun m : M => m 0 1) heq
  · simpa [reflect,σ,neg_eq_self] using congrArg (fun m : M => m 1 0) heq


def summand (H : Field ι) (k : Fin 2) (i : ι) (z : ℂ) := H i z k k

/-- Smooth Hermitian metric in the holomorphic frames of summand k. -/
structure LineMetric (E : Bundle S ι) (k : Fin 2) (h : ι → ℂ → ℂ) : Prop where
  real : ∀ i z, z ∈ (E.e i).target → conj (h i z) = h i z
  positive : ∀ i z, z ∈ (E.e i).target → 0 < (h i z).re
  smooth : ∀ i z, z ∈ (E.e i).target → ContDiffAt ℝ ∞ (h i) z
  change : ∀ i j x, x ∈ (E.e i).source → x ∈ (E.e j).source →
    h i (E.e i x) = conj (E.g i j x k k) * h j (E.e j x) * E.g i j x k k

theorem line_metric (h : E.Split) (hm : E.Metric H) (k : Fin 2) :
    LineMetric E k (summand H k) where
  real i z hz := by
    simpa [summand] using congrArg (fun m : M => m k k) (hm.hermitian i z hz)
  positive i z hz := by
    fin_cases k
    · exact pos₀ (hm.positive i z hz)
    · exact pos₁ (hm.positive i z hz)
  smooth i z hz := hm.smooth i z hz k k
  change i j x hi hj := by
    obtain ⟨h₁,h₂⟩ := h i j x hi hj
    unfold summand
    rw [hm.change i j x hi hj]
    fin_cases k <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂]

def chernLine (h : ℂ → ℂ) (z : ℂ) := (h z)⁻¹ * diff (-I) h z
def curvature (h : ℂ → ℂ) (z : ℂ) := -diff I (chernLine h) z
def adj (H : Field ι) (i : ι) (z : ℂ) := (H i z 1 1)⁻¹ * (conj (u.φ i z) * H i z 0 0)


variable {u}

theorem adjoint_entry (hm : E.Metric H) (hd : Diagonal E H)
    (he : E.Equations u.θ H A P) {i : ι} {z : ℂ} (hz : z ∈ (E.e i).target) :
    P i z 1 0 = u.adj H i z := by
  have h := congrArg (fun m : M => m 1 0) (he.adjoint i z hz)
  simp [Matrix.mul_apply,Fin.sum_univ_two,(hd i z hz).2,θ] at h
  unfold adj
  rw [← h, inv_mul_cancel_left₀ (nz₁ (hm.positive i z hz))]

theorem chern_entry (hm : E.Metric H) (hd : Diagonal E H)
    (he : E.Equations u.θ H A P) {i : ι} {z : ℂ} (hz : z ∈ (E.e i).target)
    (k : Fin 2) : A i z k k = chernLine (summand H k i) z := by
  have h := congrArg (fun m : M => m k k) (he.chern i z hz)
  have hn : H i z k k ≠ 0 := by
    fin_cases k
    · exact nz₀ (hm.positive i z hz)
    · exact nz₁ (hm.positive i z hz)
  have e : H i z k k * A i z k k = diff (-I) (summand H k i) z := by
    obtain ⟨h₁,h₂⟩ := hd i z hz
    change _ = diff (-I) (fun w => H i w k k) z
    fin_cases k <;> simpa [Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂,dM] using h
  unfold chernLine
  rw [← e]
  exact (inv_mul_cancel_left₀ hn _).symm

theorem curvature_entry (hm : E.Metric H) (hd : Diagonal E H)
    (he : E.Equations u.θ H A P) {i : ι} {z : ℂ} (hz : z ∈ (E.e i).target) (k : Fin 2) :
    (-dM I (A i) z) k k = curvature (summand H k i) z := by
  have hh : (fun t => A i t k k) =ᶠ[𝓝 z] chernLine (summand H k i) :=
    ((E.e i).open_target.eventually_mem hz).mono fun _ ht => chern_entry hm hd he ht k
  simp only [Matrix.neg_apply,dM,diff,curvature,hh.fderiv_eq]

/-- The sign in the second equation comes from dż ∧ dz = −dz ∧ dż. -/
theorem scalar_equations (hm : E.Metric H) (hd : Diagonal E H)
    (he : E.Equations u.θ H A P) {i : ι} {z : ℂ} (hz : z ∈ (E.e i).target) :
    curvature (summand H 0 i) z + u.φ i z * u.adj H i z = 0 ∧
    curvature (summand H 1 i) z - u.adj H i z * u.φ i z = 0 := by
  have h₀ := congrArg (fun m : M => m 0 0) (he.hitchin i z hz)
  have h₁ := congrArg (fun m : M => m 1 1) (he.hitchin i z hz)
  rw [← curvature_entry hm hd he hz 0,← curvature_entry hm hd he hz 1,← adjoint_entry hm hd he hz]
  constructor
  · simpa [θ,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using h₀
  · simpa [θ,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,sub_eq_add_neg] using h₁


end Arrow

/-- The two derivatives of a smooth section in holomorphic frames. -/
def covariant (t : ℂ) (N : M) (f : ℂ → V) (z : ℂ) : V :=
  fun a => diff t (fun w => f w a) z + (N *ᵥ f z) a

/-- Preservation by the connection, tested on germs of smooth sections. -/
def Flat (E : Bundle S ι) (θ A P : Field ι) (L : Family S ι) : Prop :=
  ∀ i z, z ∈ (E.e i).target → ∀ f : ℂ → V, ContDiffAt ℝ ∞ f z →
    (∀ᶠ w in 𝓝 z, f w ∈ L i ((E.e i).symm w)) →
      covariant (-I) (A i z + θ i z) f z ∈ L i ((E.e i).symm z) ∧
      covariant I (P i z) f z ∈ L i ((E.e i).symm z)

namespace Arrow

variable {u : E.Arrow}

theorem not_preserved (hu : u.Nonzero) (hm : E.Metric H) (hd : Diagonal E H)
    (he : E.Equations u.θ H A P) :
    ¬ E.Invariant P E.first ∧ ¬ E.Flat u.θ A P E.first := by
  obtain ⟨i,x,hx,hφ⟩ := hu
  let z := E.e i x
  have hz : z ∈ (E.e i).target := (E.e i).map_source hx
  have hp := hm.positive i z hz
  have hn : P i z 1 0 ≠ 0 := by
    rw [adjoint_entry hm hd he hz,adj]
    exact mul_ne_zero (inv_ne_zero (nz₁ hp)) (mul_ne_zero (by simpa [z] using hφ : conj (u.φ i z) ≠ 0) (nz₀ hp))
  constructor
  · intro hin
    have hs := hin i x hx ![1,0] ⟨hx,rfl⟩
    exact hn (by simpa [z,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hs.2)
  · intro hflat
    have hlocal : ∀ᶠ w in 𝓝 z, ![1,0] ∈ E.first i ((E.e i).symm w) :=
      ((E.e i).open_target.eventually_mem hz).mono fun _ hw => ⟨(E.e i).map_target hw,rfl⟩
    have hs := (hflat i z hz (fun _ => ![1,0]) contDiffAt_const hlocal).2
    exact hn (by simpa [covariant,diff,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hs.2)


/-- Example 4.22. The degree of the split bundle is the sum of the
degrees of its summands. The last two assertions are tested directly
on the nonzero adjoint coefficient in a holomorphic frame. -/
theorem higgs_not_flat_subbundle [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (u : E.Arrow) (h : E.Split) (hu : u.Nonzero) (degree : Family S ι → ℤ)
    (hd : degree E.first < degree E.second)
    (h₀ : degree E.first + degree E.second = 0)
    (hc : E.Correspondence degree (degree E.first + degree E.second)) :
    E.Higgs u.θ ∧ E.Stable degree 0 u.θ ∧ E.Line E.first ∧ E.Invariant u.θ E.first ∧
    ∃ H A P, E.Metric H ∧ E.Equations u.θ H A P ∧
      (∀ K, E.Harmonic u.θ K → E.Proportional H K) ∧ Diagonal E H ∧
      LineMetric E 0 (summand H 0) ∧ LineMetric E 1 (summand H 1) ∧
      (∀ i z, z ∈ (E.e i).target →
        curvature (summand H 0 i) z + u.φ i z * u.adj H i z = 0 ∧
        curvature (summand H 1 i) z - u.adj H i z * u.φ i z = 0) ∧
      ¬ E.Invariant P E.first ∧ ¬ E.Flat u.θ A P E.first := by
  have hs := u.stable h hu degree hd
  obtain ⟨H,hh,uniq⟩ := hc inferInstance inferInstance inferInstance u.θ (u.higgs h) h₀ hs
  have diag := u.diagonal h hh uniq
  obtain ⟨hm,A,P,he⟩ := hh
  rw [h₀] at hs
  exact ⟨u.higgs h,hs,h.axis_line 1,u.first_invariant,H,A,P,hm,he,uniq,diag,
    line_metric h hm 0,line_metric h hm 1,fun _ _ hz => scalar_equations hm diag he hz,
    not_preserved hu hm diag he⟩

end Arrow
end Bundle
end NonlinearBKNMorphism.Examples.HiggsCurve
