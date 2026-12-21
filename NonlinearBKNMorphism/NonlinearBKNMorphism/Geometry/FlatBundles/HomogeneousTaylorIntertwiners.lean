import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import NonlinearBKNMorphism.Geometry.FlatBundles.JointMonodromyRadical
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace ComplexFiberBundle.Geometry.FlatBundles.LinearTaylor
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearHodge.PaperGeometry AffineCoordinates
open Filter Set
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-!
Proposition 5.23(iii). Use bases of the two vector spaces. The
Taylor coefficient is defined by the actual one-variable derivative,
including degree zero. A multilinear expansion gives homogeneous
multivariate polynomials for its coordinates.
-/

abbrev Space (n : ℕ) := Fin n → ℂ
variable {n m : ℕ} {f : Space n → Space m}

def piece (f : Space n → Space m) (d : ℕ) (v : Space n) : Space m :=
  (d.factorial : ℂ)⁻¹ • iteratedDeriv d (fun t : ℂ => f (t • v)) 0

private lemma along (hf : Differentiable ℂ f) (v : Space n) :
    Differentiable ℂ (fun t : ℂ => f (t • v)) :=
  hf.comp (differentiable_id.smul_const v)

lemma hasSum_piece (hf : Differentiable ℂ f) (v : Space n) :
    HasSum (fun d => piece f d v) (f v) := by
  simpa only [piece,sub_zero,one_pow,one_smul] using
    Complex.hasSum_taylorSeries_of_entire (along hf v) 0 1

lemma uniform_piece (hf : Differentiable ℂ f) (K : Set (Space n)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun N v => ∑ d ∈ Finset.range N, piece f d v) f atTop K := by
  have hc : Continuous (fun z : ℂ × Space n => f (z.1 • z.2)) :=
    hf.continuous.comp (continuous_fst.smul continuous_snd)
  obtain ⟨C,hC⟩ := ((isCompact_sphere (0:ℂ) 2).prod hK).exists_bound_of_continuousOn
    hc.continuousOn
  have hu : Summable (fun d : ℕ => (2:ℝ)⁻¹ ^ d * C) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).mul_right _
  have bound (d : ℕ) (v : Space n) (hv : v ∈ K) : ‖piece f d v‖ ≤ (2:ℝ)⁻¹ ^ d * C := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d
      (by norm_num : (0:ℝ) < 2) (along hf v).diffContOnCl (fun t ht => hC (t,v) ⟨ht,hv⟩)
    rw [piece,norm_smul,norm_inv,Complex.norm_natCast]
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    have hd : (d.factorial : ℝ) ≠ 0 := by positivity
    rw [← mul_div_assoc,← mul_assoc,inv_mul_cancel₀ hd,one_mul,inv_pow,div_eq_inv_mul]
  have ht := tendstoUniformlyOn_tsum_nat (f := piece f) hu bound
  have he : (fun v => ∑' d, piece f d v) = f := funext fun v => (hasSum_piece hf v).tsum_eq
  rw [he] at ht
  exact ht

lemma piece_eq (hf : Differentiable ℂ f) (d : ℕ) (v : Space n) :
    piece f d v = (d.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ d f 0 (fun _ => v) := by
  have hsm := MultiComplexRegularity.differentiableOn_contDiffOn_complex
    isOpen_univ hf.differentiableOn
  rw [piece,iteratedDeriv_eq_iteratedFDeriv]
  congr 1
  simpa only [zero_add] using MultiComplex.iteratedFDeriv_line
    isOpen_univ hsm (mem_univ (0 : Space n)) v d

def HomogeneousMap (g : Space n → Space m) (d : ℕ) : Prop :=
  ∀ j, ∃ p : MvPolynomial (Fin n) ℂ, p.IsHomogeneous d ∧
    ∀ v, MvPolynomial.eval v p = g v j

lemma polynomial_piece (hf : Differentiable ℂ f) (d : ℕ) :
    HomogeneousMap (piece f d) d := by
  intro j
  let T := (d.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ d f 0
  let e := fun i l : Fin n => if i = l then (1:ℂ) else 0
  let a := fun r : Fin d → Fin n => T (fun k => e (r k)) j
  let P := fun r : Fin d → Fin n =>
    (∏ k, MvPolynomial.X (r k)) * MvPolynomial.C (a r)
  refine ⟨∑ r,P r,MvPolynomial.IsHomogeneous.sum _ _ _ ?_,?_⟩
  · intro r _
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun k => MvPolynomial.X (r k)) (fun _ => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X ℂ _)
    simpa only [P,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      add_zero] using h.mul (MvPolynomial.isHomogeneous_C _ (a r))
  intro v
  rw [piece_eq hf]
  change MvPolynomial.eval v (∑ r,P r) = T (fun _ => v) j
  have hid : (fun _ : Fin d => v) = (fun _ => ∑ i, v i • e i) :=
    funext (fun _ => pi_eq_sum_univ v)
  rw [hid,T.map_sum (fun _ i => v i • e i),Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [P,map_mul,map_prod,MvPolynomial.eval_X,MvPolynomial.eval_C]
  exact (congrFun (T.map_smul_univ (fun k => v (r k)) (fun k => e (r k))) j).symm

lemma piece_intertwines (hf : Differentiable ℂ f) (A : LinearUnits n) (B : LinearUnits m)
    (h : ∀ v, f (A.val v) = B.val (f v)) (d : ℕ) (v : Space n) :
    piece f d (A.val v) = B.val (piece f d v) := by
  let g := fun t : ℂ => f (t • v)
  let b := LinearMap.toContinuousLinearMap B.val
  have he : (fun t : ℂ => f (t • A.val v)) = b ∘ g := by
    funext t
    rw [← map_smul,h]
    rfl
  have hg : ContDiffAt ℂ ∞ g 0 := ((along hf v).analyticAt _).contDiffAt
  have hb := b.iteratedFDeriv_comp_left hg (i := d) (by simp)
  rw [piece,piece,he,map_smul,iteratedDeriv_eq_iteratedFDeriv,hb,iteratedDeriv_eq_iteratedFDeriv]
  rfl

private lemma action_polynomial {Z K : Type} (a : Z → K → ℂ) (A : Z → LinearUnits n)
    (h : ∀ k, IsPoly a (fun z => entries (A z) k)) (v : Space n) (i : Fin n) :
    IsPoly a (fun z => (A z).val v i) := by
  let s := fun j z => v j * entries (A z) (true,i,j)
  have hs : IsPoly a (fun z => ∑ j, s j z) :=
    poly_sum s (fun j => (poly_const _ _).mul (h _))
  have he : (fun z => (A z).val v i) = (fun z => ∑ j,s j z) := by
    funext z
    have hx := congrArg (fun x => (A z).val x i) (pi_eq_sum_univ v)
    simpa only [s,entries,ite_true,map_sum,map_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,eq_comm] using hx
  rw [he]
  exact hs

lemma closed_equation {g : Space n → Space m} {d : ℕ} (hp : HomogeneousMap g d)
    (v : Space n) :
    let S := {p : LinearUnits n × LinearUnits m | g (p.1.val v) = p.2.val (g v)}
    productZarClosure S = S := by
  let S := {p : LinearUnits n × LinearUnits m | g (p.1.val v) = p.2.val (g v)}
  let a := productEntries (n := n) (m := m)
  have h₁ (i : Fin n) : IsPoly a (fun p => p.1.val v i) :=
    action_polynomial a Prod.fst (fun k => poly_var _ (Sum.inl k)) v i
  have h₂ (j : Fin m) : IsPoly a (fun p => p.2.val (g v) j) :=
    action_polynomial a Prod.snd (fun k => poly_var _ (Sum.inr k)) (g v) j
  refine Set.Subset.antisymm ?_ (subset_zar a S)
  intro z hz
  change g (z.1.val v) = z.2.val (g v)
  funext j
  obtain ⟨p,_,he⟩ := hp j
  rw [← he]
  apply sub_eq_zero.mp
  apply ((poly_eval h₁ p).sub (h₂ j)).zero_on (D := S) _ hz
  intro u hu
  rw [he]
  exact sub_eq_zero.mpr (congrFun hu j)

def Expansion (f : Space n → Space m) (D : Set (LinearUnits n × LinearUnits m)) : Prop :=
  (∀ d, HomogeneousMap (piece f d) d) ∧
  (∀ v, HasSum (fun d => piece f d v) (f v)) ∧
  (∀ K : Set (Space n), IsCompact K →
    TendstoUniformlyOn (fun N v => ∑ d ∈ Finset.range N, piece f d v) f atTop K) ∧
  (∀ p ∈ productZarClosure D, ∀ (d : ℕ) (v : Space n),
    piece f d (p.1.val v) = p.2.val (piece f d v)) ∧
  ∀ p ∈ productZarClosure D, ∀ v, f (p.1.val v) = p.2.val (f v)

theorem entire_intertwining (hf : Differentiable ℂ f)
    {D : Set (LinearUnits n × LinearUnits m)}
    (h : ∀ p ∈ D, ∀ v, f (p.1.val v) = p.2.val (f v)) :
    Expansion f D := by
  have hp : ∀ p ∈ productZarClosure D, ∀ (d : ℕ) (v : Space n),
      piece f d (p.1.val v) = p.2.val (piece f d v) := by
    intro p hP d v
    let S := {z : LinearUnits n × LinearUnits m |
      piece f d (z.1.val v) = z.2.val (piece f d v)}
    have hs : productZarClosure S = S := closed_equation (polynomial_piece hf d) v
    change p ∈ S
    rw [← hs]
    intro Q hQ
    exact hP Q (fun z hz => hQ z (piece_intertwines hf z.1 z.2 (h z hz) d v))
  refine ⟨polynomial_piece hf,hasSum_piece hf,uniform_piece hf,hp,?_⟩
  intro p hP v
  have hB : HasSum (fun d => p.2.val (piece f d v)) (p.2.val (f v)) :=
    (LinearMap.toContinuousLinearMap p.2.val).hasSum (hasSum_piece hf v)
  have he := hasSum_piece hf (p.1.val v)
  simp_rw [hp p hP] at he
  exact he.unique hB

universe u

variable {S : KahlerBase.{u}} {X Y : ReductiveOfKahlerType S}

/-- Choice of complex linear coordinates for the standard vector
action. Allow a different faithful matrix presentation of the group,
and indeed any algebraic linear representation. -/
structure LinearCoordinates (X : ReductiveOfKahlerType S) (n : ℕ) where
  basis : X.Y.carrier ≃ Space n
  hol : MDifferentiable 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Space n) basis
  inverse : MDifferentiable 𝓘(ℂ,Space n) 𝓘(ℂ,X.Y.model) basis.symm
  matrix : X.G.Points →* LinearUnits n
  regular : ∀ i, IsPoly X.G.coord (fun g => entries (matrix g) i)
  standard : ∀ g y, basis (X.act g y) = (matrix g).val (basis y)

/-- In the natural GL presentation the regularity condition is
automatic, including for the inverse-matrix entries. -/
def standardCoordinates (X : ReductiveOfKahlerType S)
    (e : X.Y.carrier ≃ Space X.G.n)
    (he : MDifferentiable 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Space X.G.n) e)
    (hi : MDifferentiable 𝓘(ℂ,Space X.G.n) 𝓘(ℂ,X.Y.model) e.symm)
    (ha : ∀ g y, e (X.act g y) = g.val.val (e y)) : LinearCoordinates X X.G.n where
  basis := e
  hol := he
  inverse := hi
  matrix := X.G.subgroup.subtype
  regular := fun i => poly_var X.G.coord i
  standard := ha

variable (A : LinearCoordinates X n) (B : LinearCoordinates Y m)

def reference (F : FlatMorphism X Y) : Space n → Space m :=
  B.basis ∘ F.ψ.toFun ∘ A.basis.symm

def pairedMatrices : Set (LinearUnits n × LinearUnits m) :=
  Set.range (fun γ : S.PiOne => (A.matrix (X.ρ γ),B.matrix (Y.ρ γ)))

lemma matrix_closure (g : LinearUnits X.G.n × LinearUnits Y.G.n)
    (hg : g ∈ jointMonodromyClosure X Y) :
    (A.matrix ⟨g.1,(joint_monodromy_in_product X Y g hg).1⟩,
     B.matrix ⟨g.2,(joint_monodromy_in_product X Y g hg).2⟩) ∈
      productZarClosure (pairedMatrices A B) := by
  let a := pairCoords X.G.coord Y.G.coord
  let r : X.G.Points × Y.G.Points → LinearUnits n × LinearUnits m :=
    fun p => (A.matrix p.1,B.matrix p.2)
  have hr : PolyMap a productEntries r := by
    intro i
    cases i with
    | inl i =>
      have ht : PolyMap a X.G.coord Prod.fst := fun k => poly_var a (Sum.inl k)
      exact (A.regular i).comp ht
    | inr i =>
      have ht : PolyMap a Y.G.coord Prod.snd := fun k => poly_var a (Sum.inr k)
      exact (B.regular i).comp ht
  let t : X.G.Points × Y.G.Points :=
    (⟨g.1,(joint_monodromy_in_product X Y g hg).1⟩,⟨g.2,(joint_monodromy_in_product X Y g hg).2⟩)
  let D := Set.range (fun γ : S.PiOne => (X.ρ γ,Y.ρ γ))
  have ht : t ∈ zar a D := by
    intro P hP
    change g ∈ productZarClosure ((pairedMonodromy X Y).range :
      Set (LinearUnits X.G.n × LinearUnits Y.G.n)) at hg
    apply hg P
    rintro _ ⟨γ,rfl⟩
    exact hP (X.ρ γ,Y.ρ γ) ⟨γ,rfl⟩
  change r t ∈ zar productEntries (pairedMatrices A B)
  apply hr.maps_zar _ ht
  rintro _ ⟨γ,rfl⟩
  exact subset_zar productEntries (pairedMatrices A B) ⟨γ,rfl⟩

/-- The homogeneous polynomials, convergence on compact sets,
and simultaneous intertwining on the whole paired Zariski closure,
including all connected components. -/
theorem homogeneousTaylorIntertwiners (F : FlatMorphism X Y) :
    Expansion (reference A B F) (pairedMatrices A B) ∧
    ∀ (g : LinearUnits X.G.n × LinearUnits Y.G.n)
      (hg : g ∈ jointMonodromyClosure X Y) (y : X.Y.carrier),
      F.ψ (X.act ⟨g.1,(joint_monodromy_in_product X Y g hg).1⟩ y) =
        Y.act ⟨g.2,(joint_monodromy_in_product X Y g hg).2⟩ (F.ψ y) := by
  have hf : Differentiable ℂ (reference A B F) := by
    intro x
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((B.hol.comp (F.ψ.holomorphic.comp A.inverse)) x)
  have h : Expansion (reference A B F) (pairedMatrices A B) := by
    apply entire_intertwining hf
    rintro _ ⟨γ,rfl⟩ v
    have he : A.basis.symm ((A.matrix (X.ρ γ)).val v) =
        X.act (X.ρ γ) (A.basis.symm v) := by
      apply A.basis.injective
      rw [Equiv.apply_symm_apply,A.standard,Equiv.apply_symm_apply]
    simp only [reference,Function.comp_apply,he,F.equivariant,B.standard]
  refine ⟨h,?_⟩
  intro g hg y
  have he := h.2.2.2.2 _ (matrix_closure A B g hg) (A.basis y)
  apply B.basis.injective
  simpa only [reference,Function.comp_apply,← A.standard,B.standard,
    Equiv.symm_apply_apply] using he

/-- In the standard presentation of GL(V), a basis identifies the
reference fiber with the complex coordinate vector space. The last
condition identifies the action in this same basis. -/
structure StandardGL (X : ReductiveOfKahlerType S) where
  full : X.G.subgroup = ⊤
  basis : X.Y.carrier ≃ Space X.G.n
  hol : MDifferentiable 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Space X.G.n) basis
  inverse : MDifferentiable 𝓘(ℂ,Space X.G.n) 𝓘(ℂ,X.Y.model) basis.symm
  action : ∀ g y, basis (X.act g y) = g.val.val (basis y)

def StandardGL.coordinates (a : StandardGL X) : LinearCoordinates X X.G.n :=
  standardCoordinates X a.basis a.hol a.inverse a.action

/-- The coefficients computed by iterated derivatives give the actual
Taylor series along every complex line, at every parameter value. -/
lemma along_series (hf : Differentiable ℂ f) (v : Space n) (z : ℂ) :
    HasSum (fun d => z ^ d • piece f d v) (f (z • v)) := by
  have h := Complex.hasSum_taylorSeries_of_entire (along hf v) 0 z
  simp only [sub_zero] at h
  convert h using 1
  funext d
  exact smul_comm _ _ _

/-- Proposition 5.23(iii) for the standard GL actions, without a
polynomiality premise. Here the subgroup J is the actual paired
monodromy closure on the original base. -/
theorem standardHomogeneousTaylorIntertwiners (a : StandardGL X) (b : StandardGL Y)
    (F : FlatMorphism X Y) :
    let ψ := b.basis ∘ F.ψ.toFun ∘ a.basis.symm
    (∀ d, HomogeneousMap (piece ψ d) d) ∧
    (∀ v z, HasSum (fun d => (z : ℂ) ^ d • piece ψ d v) (ψ (z • v))) ∧
    (∀ K : Set (Space X.G.n), IsCompact K →
      TendstoUniformlyOn (fun N v => ∑ d ∈ Finset.range N, piece ψ d v) ψ atTop K) ∧
    (∀ g ∈ jointMonodromyClosure X Y, ∀ d v,
      piece ψ d (g.1.val v) = g.2.val (piece ψ d v)) ∧
    ∀ g ∈ jointMonodromyClosure X Y, ∀ v, ψ (g.1.val v) = g.2.val (ψ v) := by
  intro ψ
  have h := (homogeneousTaylorIntertwiners a.coordinates b.coordinates F).1
  have hf : Differentiable ℂ ψ := by
    intro x
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((b.hol.comp (F.ψ.holomorphic.comp a.inverse)) x)
  have cl (g) (hg : g ∈ jointMonodromyClosure X Y) :
      g ∈ productZarClosure (pairedMatrices a.coordinates b.coordinates) :=
    matrix_closure a.coordinates b.coordinates g hg
  exact ⟨h.1,along_series hf,h.2.2.1,fun g hg => h.2.2.2.1 g (cl g hg),
    fun g hg => h.2.2.2.2 g (cl g hg)⟩

end ComplexFiberBundle.Geometry.FlatBundles.LinearTaylor
end
