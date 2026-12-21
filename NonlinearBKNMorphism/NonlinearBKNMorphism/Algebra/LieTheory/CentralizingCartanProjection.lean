import NonlinearBKNMorphism.Algebra.LieTheory.BoundedConjugationFixesRayClass
import Mathlib.Analysis.InnerProductSpace.Calculus
import Batteries.Tactic.OpenPrivate

/-!
# Compact forms and the tangent metric on G/K

In the bounded displacement argument for Li–Sheng, Theorem 5.16,
the Lie algebra represented in the exponential chart has compact
real form k. We derive complete reducibility of its adjoint action
using the Haar form already constructed for the real-weight proof.
The real inner product of the quotient need not be the Haar form.
-/

noncomputable section

open Filter
open scoped Topology ComplexConjugate RealInnerProductSpace
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.BoundedConjugationFixesRayClass
open private ExpChart.invariant_form ExpChart.symmetric_cartan ExpChart.ad_smul
  ExpChart.velocity ExpChart.Ad_one from NonlinearBKNMorphism.Algebra.LieTheory.CartanAdjointWeightFlow
open private bracketAdd bracketSelf from NonlinearBKNMorphism.Algebra.LieTheory.BoundedConjugationFixesRayClass

namespace ComplexFiberBundle.Algebra.LieGroups.Ray

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (c : ExpChart G E) (K : Subgroup G)

def Spans : Prop := ∀ v : E, ∃ x ∈ c.realLie K, ∃ y ∈ c.realLie K, v = x + Complex.I • y

section Adjoint
variable [FiniteDimensional ℂ E] [T2Space G]

/-- Orthogonality to an arbitrary submodule can be tested on a finite basis.
Use the nondegenerate restriction to build the direct sum decomposition. -/
private theorem orthogonalSum {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (B : U → U →ₗ[ℂ] ℂ)
    (hc : ∀ x y, B x y = conj (B y x)) (hp : ∀ x, x ≠ 0 → B x x ≠ 0)
    (J : Submodule ℂ U) :
    ∃ Q : Submodule ℂ U, Disjoint J Q ∧ J ⊔ Q = ⊤ ∧
      ∀ x : U, x ∈ Q ↔ ∀ a ∈ J, B a x = 0 := by
  classical
  let d := Module.finrank ℂ J
  let e := Module.finBasis ℂ J
  let M : U →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi fun i => B (e i).val
  have orth (x : U) : x ∈ LinearMap.ker M ↔ ∀ a ∈ J, B a x = 0 := by
    rw [LinearMap.mem_ker]
    constructor
    · intro hx a ha
      have h : (B x).comp J.subtype = 0 := by
        apply e.ext
        intro i
        change B x (e i).val = 0
        have hi : B (e i).val x = 0 := congrFun hx i
        rw [hc,hi,map_zero]
      have hax : B x a = 0 := LinearMap.congr_fun h ⟨a,ha⟩
      rw [hc,hax,map_zero]
    · exact fun h => funext fun i => h (e i).val (e i).property
  have hd : Disjoint J (LinearMap.ker M) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hq
    by_contra h
    exact hp x h ((orth x).mp hq x hx)
  refine ⟨LinearMap.ker M,hd,?_,orth⟩
  let R := M.comp J.subtype
  have inj : Function.Injective R := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have h₀ : u.val = 0 := (Submodule.disjoint_def.mp hd) u.val u.property (LinearMap.mem_ker.mpr hu)
    exact Subtype.ext h₀
  have surj : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [d])).mp inj
  apply top_unique
  intro x _
  obtain ⟨v,hv⟩ := surj (M x)
  refine Submodule.mem_sup.mpr ⟨v.val,v.property,x-v.val,?_,add_sub_cancel _ _⟩
  have e' : M v.val = M x := hv
  rw [LinearMap.mem_ker,map_sub,e',sub_self]

/-- A compact real form supplies the adjoint splitting required by
the bounded-conjugation argument. -/
theorem adjointReductive (compact : IsCompact (K : Set G)) (span : Spans c K) :
    AdjointCompletelyReducible c := by
  let compactK : CompactSpace K := isCompact_iff_compactSpace.mp compact
  obtain ⟨B,hc,hp,hi⟩ := ExpChart.invariant_form c K
  intro J hj
  obtain ⟨Q,hd,hq,orth⟩ := orthogonalSum B hc hp J
  have stable (x : E) (hx : x ∈ c.realLie K) (v : E) (hv : v ∈ Q) :
      c.ad (Complex.I • x) v ∈ Q := by
    have symm := ExpChart.symmetric_cartan c x B hc
      (fun t a b => hi ⟨c.exp (t • x),hx t⟩ a b)
    apply (orth _).mpr
    intro a ha
    rw [← symm]
    exact (orth v).mp hv _ (hj _ a ha)
  refine ⟨Q,hd,hq,?_⟩
  intro u v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := span u
  rw [bracketAdd c]
  refine Q.add_mem ?_ (stable y hy v hv)
  have h := Q.smul_mem (-Complex.I) (stable x hx v hv)
  rw [ExpChart.ad_smul c,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at h
  exact h

end Adjoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A K-invariant real metric on the tangent space of G/K. The tangent
space is presented as a quotient, with q the quotient map followed by a
real frame. The metric on p = i k is the pullback along q. -/
structure TangentMetric (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  q : E →L[ℝ] V
  onto : Function.Surjective q
  kernel : ∀ x : E, q x = 0 ↔ x ∈ c.realLie K
  invariant : ∀ g ∈ K, ∀ x : E, ‖q (c.Ad g x)‖ = ‖q x‖

def pSpace : Set E := (fun x : E => Complex.I • x) '' c.realLie K

def Direct : Prop := ∀ x ∈ c.realLie K, Complex.I • x ∈ c.realLie K → x = 0

variable (h : TangentMetric c K V)

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
/-- Recover the unique p component and identify its metric coordinates. -/
theorem cartan_decomposition (span : Spans c K) (direct : Direct c K) (b : E) :
    ∃ p ∈ pSpace c K, b - p ∈ c.realLie K ∧ h.q b = h.q p ∧
      ∀ r ∈ pSpace c K, b - r ∈ c.realLie K → r = p := by
  obtain ⟨x,hx,y,hy,hb⟩ := span b
  have e : h.q b = h.q (Complex.I • y) := by
    rw [hb,map_add,(h.kernel x).mpr hx,zero_add]
  refine ⟨_,⟨y,hy,rfl⟩,?_,e,?_⟩
  · rwa [hb,add_sub_cancel_right]
  rintro _ ⟨z,hz,rfl⟩ hr
  have h₁ : z - y ∈ c.realLie K := by
    rw [← h.kernel,map_sub,(h.kernel z).mpr hz,(h.kernel y).mpr hy,sub_self]
  have h₂ : Complex.I • (z-y) ∈ c.realLie K := by
    rw [← h.kernel,smul_sub,map_sub,← e]
    rw [← h.kernel,map_sub] at hr
    exact sub_eq_zero.mpr (sub_eq_zero.mp hr).symm
  exact congrArg (fun t : E => Complex.I • t) (sub_eq_zero.mp (direct _ h₁ h₂))

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
theorem invariant_pairing (g : G) (hg : g ∈ K) (x y : E) :
    inner ℝ (h.q (c.Ad g x)) (h.q (c.Ad g y)) = inner ℝ (h.q x) (h.q y) := by
  have u := h.invariant g hg (x+y)
  rw [map_add,map_add,map_add] at u
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      u,h.invariant g hg,h.invariant g hg]

/-- Differentiate the K action along exp(tX) with A = iX. Testing the
second entry at iU yields orthogonality to [A,U], without comparison
to a metric on the whole group. -/
theorem ad_orthogonal (A : E) (hA : A ∈ pSpace c K) (U : E) :
    inner ℝ (h.q A) (h.q (c.ad A U)) = 0 := by
  obtain ⟨X,hX,rfl⟩ := hA
  let Y := Complex.I • X
  let W := Complex.I • U
  let f := fun (v : E) (t : ℝ) => h.q (c.Ad (c.exp (t • X)) v)
  have df (v : E) : HasDerivAt (f v) (h.q (c.ad X v)) 0 :=
    h.q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ExpChart.velocity c X v)
  have dh := HasDerivAt.inner ℝ (df Y) (df W)
  have hs : (fun t => inner ℝ (f Y t) (f W t)) =
      fun _ : ℝ => inner ℝ (h.q Y) (h.q W) :=
    funext fun t => invariant_pairing c K h _ (hX t) Y W
  rw [hs] at dh
  have hy : c.ad X Y = 0 := by
    unfold Y
    rw [map_smul,bracketSelf c,smul_zero]
  have hw : c.ad X W = c.ad Y U := by
    unfold W Y
    rw [map_smul,ExpChart.ad_smul c]
  have hf : f Y 0 = h.q Y := by
    unfold f
    rw [zero_smul,c.exp_zero,ExpChart.Ad_one c]
  have he := dh.unique (hasDerivAt_const (0 : ℝ) _)
  rw [hy,map_zero,inner_zero_left,add_zero,hw,hf] at he
  exact he

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
theorem positive_in_range (A : E) :
    positiveWeightSpace c A ≤ LinearMap.range (c.ad A) := by
  refine iSup_le fun r => iSup_le fun hr => ?_
  intro x hx
  have e : c.ad A x = (r : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  exact ⟨(r : ℂ)⁻¹ • x,by rw [map_smul,e,inv_smul_smul₀ hn]⟩

theorem positive_orthogonal (A : E) (hA : A ∈ pSpace c K)
    (u : E) (hu : u ∈ positiveWeightSpace c A) :
    inner ℝ (h.q A) (h.q u) = 0 := by
  obtain ⟨v,rfl⟩ := positive_in_range c A hu
  exact ad_orthogonal c K h A hA v

end ComplexFiberBundle.Algebra.LieGroups.Ray
end
