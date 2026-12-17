import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import ComplexFiberBundle.Geometry.HodgeVariation.GramTrace

noncomputable section
open Filter Complex
open scoped ComplexConjugate Topology InnerProductSpace ContDiff Matrix
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Matrix.Norms.Operator
variable {n : ℕ}
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ
local notation "⟪" a ", " b "⟫" => inner ℂ a b

def cross (e f : Fin n → E) : 𝕄 := Matrix.of (fun i j => ⟪e i,f j⟫)

def byFrame (e : Fin n → E) (K : 𝕄) (i : Fin n) : E := ∑ j, K j i • e j

theorem cross_change (e f : Fin n → E) (K : 𝕄) :
    cross (byFrame e K) (byFrame f K) = Kᴴ * cross e f * K := by
  ext i j
  simp only [byFrame,cross,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    inner_sum,sum_inner,inner_smul_left,inner_smul_right,Finset.sum_mul,Finset.mul_sum,star_def]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

def residual (e : Fin n → E) (v : E) := v - ∑ j, ⟪e j,v⟫ • e j

theorem residual_orth {e : Fin n → E} (he : Orthonormal ℂ e) (v : E) {u : E}
    (hu : u ∈ Submodule.span ℂ (Set.range e)) : ⟪u,residual e v⟫ = 0 := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    simp [residual,inner_sub_right,inner_sum,inner_smul_right,orthonormal_iff_ite.mp he]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,zero_add]
  | smul a x _ hx => rw [inner_smul_left,hx,mul_zero]

theorem residual_eq_zero {e : Fin n → E} (he : Orthonormal ℂ e) (v : E) :
    residual e v = 0 ↔ v ∈ Submodule.span ℂ (Set.range e) := by
  have hm : ∑ j, ⟪e j,v⟫ • e j ∈ Submodule.span ℂ (Set.range e) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  constructor
  · intro h
    rwa [sub_eq_zero.mp h]
  intro h
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp
    (residual_orth he v (Submodule.sub_mem _ h hm))

theorem residual_norm {e : Fin n → E} (he : Orthonormal ℂ e) (v : E) :
    ⟪residual e v,residual e v⟫ =
      ⟪v,v⟫ - ∑ j, ⟪e j,v⟫ * ⟪v,e j⟫ := by
  have hm : ∑ j, ⟪e j,v⟫ • e j ∈ Submodule.span ℂ (Set.range e) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have h := residual_orth he v hm
  exact (inner_sub_left _ _ _).trans (by
    rw [h,sub_zero]
    simp only [residual,inner_sub_right,inner_sum,inner_smul_right])

theorem trace_residual {e : Fin n → E} (he : Orthonormal ℂ e) (f : Fin n → E) :
    (cross f f).trace - (cross e f * cross f e).trace =
      ∑ i, ⟪residual e (f i),residual e (f i)⟫ := by
  simp only [Matrix.trace,Matrix.diag_apply,cross,Matrix.of_apply,Matrix.mul_apply,
    residual_norm he,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]

theorem trace_higgs {e : Fin n → E} (he : Orthonormal ℂ e) (P Q : E →L[ℂ] E)
    (hadj : ∀ v w, ⟪P v,w⟫ = ⟪v,Q w⟫)
    (hp : ∀ i, P (e i) ∈ Submodule.span ℂ (Set.range e)) :
    (cross (P ∘ e) (P ∘ e)).trace = (cross e (Q ∘ e) * cross (Q ∘ e) e).trace := by
  have h := trace_residual he (P ∘ e)
  simp only [Function.comp_apply,(fun i => (residual_eq_zero he _).mpr (hp i)),
    inner_zero_left,Finset.sum_const_zero,sub_eq_zero] at h
  have hq : cross (P ∘ e) e = cross e (Q ∘ e) := by
    ext i j
    exact hadj _ _
  have hr : cross e (P ∘ e) = cross (Q ∘ e) e := by
    ext i j
    exact (inner_conj_symm _ _).symm.trans
      ((congrArg (starRingEnd ℂ) (hadj _ _)).trans (inner_conj_symm _ _))
  rw [h,hq,hr,Matrix.trace_mul_comm]

theorem byFrame_mul (e : Fin n → E) (K L : 𝕄) :
    byFrame (byFrame e K) L = byFrame e (K * L) := by
  funext i
  simp only [byFrame,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem byFrame_one (e : Fin n → E) : byFrame e 1 = e := by
  funext i
  simp [byFrame,Matrix.one_apply]

theorem byFrame_mem {e : Fin n → E} {U : Submodule ℂ E} (h : ∀ j, e j ∈ U)
    (K : 𝕄) (i : Fin n) : byFrame e K i ∈ U :=
  Submodule.sum_mem _ fun j _ => U.smul_mem (K j i) (h j)

theorem byFrame_span (e : Fin n → E) (K L : 𝕄) (h : K * L = 1) :
    Submodule.span ℂ (Set.range (byFrame e K)) = Submodule.span ℂ (Set.range e) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,rfl⟩
  · exact byFrame_mem (e:=e) (U:=Submodule.span ℂ (Set.range e))
      (fun j => Submodule.subset_span ⟨j,rfl⟩) K i
  · have he : byFrame (byFrame e K) L = e := by rw [byFrame_mul,h,byFrame_one]
    have hm := byFrame_mem (fun j => Submodule.subset_span
      (show byFrame e K j ∈ Set.range (byFrame e K) from ⟨j,rfl⟩)) L i
    rw [he] at hm
    exact hm

theorem byFrame_map (e : Fin n → E) (K : 𝕄) (P : E →L[ℂ] E) :
    byFrame (P ∘ e) K = P ∘ byFrame e K := by
  funext i
  simp [byFrame]

theorem orthonormal_frame (e : Fin n → E) (h : LinearIndependent ℂ e) :
    ∃ K L : 𝕄, K * L = 1 ∧ Orthonormal ℂ (byFrame e K) := by
  let U := Submodule.span ℂ (Set.range e)
  let b : Module.Basis (Fin n) ℂ U := Module.Basis.span h
  let : FiniteDimensional ℂ U := Module.Finite.of_basis b
  let c : OrthonormalBasis (Fin n) ℂ U := InnerProductSpace.gramSchmidtOrthonormalBasis
    (Module.finrank_eq_card_basis b) b
  let K := b.toMatrix c
  let L := c.toBasis.toMatrix b
  refine ⟨K,L,?_,?_⟩
  · exact (b.toMatrix_mul_toMatrix c.toBasis b).trans b.toMatrix_self
  have hK (i : Fin n) : byFrame e K i = (c i : E) := by
    have h' := congrArg U.subtype (b.sum_repr (c i))
    simp only [map_sum,map_smul] at h'
    apply Eq.trans _ h'
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun v : E => K j i • v) (Module.Basis.coe_span_apply h j).symm
  rw [orthonormal_iff_ite]
  intro i j
  rw [hK,hK]
  exact orthonormal_iff_ite.mp c.orthonormal i j

theorem cross_self {e : Fin n → E} (h : Orthonormal ℂ e) : cross e e = 1 := by
  ext i j
  exact orthonormal_iff_ite.mp h i j

theorem cross_real (e : Fin n → E) : ((cross e e).det.re : ℂ) = (cross e e).det := by
  apply conj_eq_iff_re.mp
  have h : (cross e e)ᴴ = cross e e := by
    ext i j
    exact inner_conj_symm _ _
  rw [← star_def,← Matrix.det_conjTranspose,h]

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature