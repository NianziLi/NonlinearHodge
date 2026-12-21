import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FixedClasses
import NonlinearBKNMorphism.Analysis.HarmonicMaps.DisplacementCompactnessModuloCentralizer

/-!
# Centralizer normalization from fixed representatives

We use the ray and minimizer arguments of ReductiveRayCentralizerDirection
and DisplacementCompactnessModuloCentralizer. The sole use of a reductive
closure in the argument was lifting the fixed class of the escape direction
modulo the positive weight space. We isolate exactly this property so that
it can also be verified with the matrix coordinates in Definition 5.20.
-/

noncomputable section

open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.BoundedConjugationFixesRayClass
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

namespace ComplexFiberBundle.Algebra.LieGroups.Ray

variable {G : Type*} {E : Type*} {Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [Group Γ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- B centralizes the monodromy infinitesimally and P is its unique
p-component. In the quotient frame of G/K the pairing of A with P is
exactly the norm squared of A. -/
theorem rayDirectionFixedClass (c : ExpChart G E) (K : Subgroup G)
    (compact : IsCompact (K : Set G)) (span : Spans c K) (direct : Direct c K)
    (h : TangentMetric c K V) (ρ : Γ →* G)
    (red : FixedClasses c ρ)
    (A : E) (hA : A ∈ pSpace c K)
    (bounded : ∀ γ, IsCompact (closure
      ((fun t : ℝ => c.exp ((-t) • A) * ρ γ * c.exp (t • A)) '' Set.Ici (0 : ℝ)))) :
    ∃ B : E, (∀ γ, c.Ad (ρ γ) B = B) ∧ B - A ∈ positiveWeightSpace c A ∧
      ∃ P ∈ pSpace c K, B - P ∈ c.realLie K ∧
        (∀ Q ∈ pSpace c K, B - Q ∈ c.realLie K → Q = P) ∧
        inner ℝ (h.q A) (h.q P) = ‖h.q A‖ ^ 2 := by
  have hr := adjointReductive c K compact span
  have ray (γ : Γ) := invarianceAndRayClass c hr K compact A hA (ρ γ) (bounded γ)
  let N := positiveWeightSpace c A
  have stable (γ : Γ) (v : E) (hv : v ∈ N) : c.Ad (ρ γ) v ∈ N := by
    change c.Ad (ρ γ) v ∈ positiveWeightSpace c A
    rw [← (ray γ).1]
    exact ⟨v,hv,rfl⟩
  obtain ⟨B,hB,hfix⟩ := red N stable A (fun γ => (ray γ).2)
  obtain ⟨P,hP,hBP,e,uniq⟩ := cartan_decomposition c K h span direct B
  refine ⟨B,hfix,hB,P,hP,hBP,uniq,?_⟩
  have hzero := positive_orthogonal c K h A hA (B-A) hB
  rw [map_sub,inner_sub_right,e,real_inner_self_eq_norm_sq] at hzero
  exact sub_eq_zero.mp hzero

end ComplexFiberBundle.Algebra.LieGroups.Ray
end

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

namespace ComplexFiberBundle.Analysis.HarmonicMaps
open private commutingSet minimizingTranslate expCentralizes perpendicular from NonlinearBKNMorphism.Analysis.HarmonicMaps.DisplacementCompactnessModuloCentralizer
open Cartan

variable {G : Type*} {E : Type*} {Γ : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [Group Γ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ExpChart G E} {K : Subgroup G} {h : TangentMetric c K V}

private theorem boundedMinimizersFixedClass (D : Gauge c K h) (ρ : Γ →* G)
    (red : FixedClasses c ρ)
    (x z : ℕ → G) (hz : ∀ n, z n ∈ commutingSet ρ)
    (min : ∀ n, ∀ v ∈ commutingSet ρ, D.F (z n * x n) ≤ D.F (v * x n))
    (disp : ∀ γ, ∃ R : ℝ, ∀ n, D.F ((x n)⁻¹ * ρ γ * x n) ≤ R) :
    ∃ R : ℝ, ∀ n, D.F (z n * x n) ≤ R := by
  by_contra hu
  let y := fun n => z n * x n
  obtain ⟨j,r,X,A,hA,ha,tx,tr,hx⟩ := D.escape y hu
  have xp (n) : X n ∈ pSpace c K := (hx n).2.1
  have xu (n) : ‖h.q (X n)‖ = 1 := (hx n).2.2.1
  have endpoint (γ : Γ) (n : ℕ) :
      D.F (line c (X n) (ρ γ) (X n) (r n)) =
        D.F ((x (j n))⁻¹ * ρ γ * x (j n)) := by
    let i := j n
    have ec : (y i)⁻¹ * ρ γ * y i = (x i)⁻¹ * ρ γ * x i := by
      calc
        _ = (x i)⁻¹ * ((z i)⁻¹ * (ρ γ * z i)) * x i := by unfold y; group
        _ = _ := by rw [← hz i γ,inv_mul_cancel_left]
    obtain ⟨k,hk,ek⟩ := (hx n).2.2.2.2
    have e : (y i)⁻¹ * ρ γ * y i =
        k⁻¹ * line c (X n) (ρ γ) (X n) (r n) * k := by
      change (y (j n))⁻¹ * ρ γ * y (j n) = _
      rw [ek]
      simp only [line,neg_smul,expMinus c,mul_inv_rev,mul_assoc]
    have f := congrArg D.F (e.symm.trans ec)
    rw [D.rightK _ hk,D.leftK _ (K.inv_mem hk)] at f
    exact f
  have ray (γ : Γ) : IsCompact (closure
      ((fun t : ℝ => c.exp ((-t) • A) * ρ γ * c.exp (t • A)) '' Set.Ici 0)) := by
    obtain ⟨R,hR⟩ := disp γ
    refine D.rayCompact xp tx tr (ρ γ) R ?_
    intro n
    rw [endpoint γ n]
    exact hR _
  obtain ⟨B,fixB,_,P,_,hBP,_,pair⟩ :=
    rayDirectionFixedClass c K D.compactK D.span D.direct h ρ red A hA ray
  have low (n : ℕ) (s : ℝ) : r n ≤ D.F (c.exp (s • B) * c.exp (r n • X n)) := by
    have hs := expCentralizes (c := c) ρ B fixB s
    have hc : c.exp (s • B) * z (j n) ∈ commutingSet ρ := by
      intro γ
      rw [mul_assoc,hz (j n) γ,← mul_assoc,hs γ,mul_assoc]
    have m := min (j n) _ hc
    have er : D.F (y (j n)) = r n := (hx n).2.2.2.1
    obtain ⟨k,hk,ek⟩ := (hx n).2.2.2.2
    rw [mul_assoc] at m
    change D.F (y (j n)) ≤ D.F (c.exp (s • B) * y (j n)) at m
    rw [er,ek,← mul_assoc,D.rightK _ hk] at m
    exact m
  have orth := perpendicular D ha xp xu tx tr B low
  have ep := (h.kernel _).mpr hBP
  rw [map_sub] at ep
  rw [sub_eq_zero.mp ep] at orth
  rw [ha] at pair
  linarith

/-- Compactness of a pointwise bounded-displacement sequence modulo the
representation centralizer. The distance assumptions are symmetry, the triangle inequality, G-invariance and the
symmetric-space radial formula. The quotient carries its quotient topology. -/
theorem displacementCompactnessFixedClass
    (c : ExpChart G E) (K : Subgroup G) (compact : IsCompact (K : Set G))
    (span : Spans c K) (direct : Direct c K) (h : TangentMetric c K V)
    (ρ : Γ →* G)
    (red : FixedClasses c ρ)
    (d : G ⧸ K → G ⧸ K → ℝ)
    (symm : ∀ a b, d a b = d b a)
    (triangle : ∀ a b u, d a u ≤ d a b + d b u)
    (invariant : ∀ (g : G) (a b : G ⧸ K), d (g • a) (g • b) = d a b)
    (radial : ∀ X ∈ pSpace c K,
      d (QuotientGroup.mk (1 : G)) (QuotientGroup.mk (c.exp X)) = ‖h.q X‖)
    (x : ℕ → G ⧸ K)
    (bounded : ∀ γ : Γ, ∃ R : ℝ, ∀ n : ℕ, d (x n) (ρ γ • x n) ≤ R) :
    ∃ z : ℕ → G, (∀ n, z n ∈ Subgroup.centralizer (Set.range ρ)) ∧
      IsCompact (closure (Set.range (fun n => z n • x n))) := by
  let p : G → G ⧸ K := QuotientGroup.mk
  have pm (g a : G) : g • p a = p (g*a) := rfl
  have move (a b : G) : d (p a) (p b) = d (p 1) (p (a⁻¹*b)) := by
    have e := invariant a (p 1) (p (a⁻¹*b))
    rw [pm,pm,mul_one,← mul_assoc,mul_inv_cancel,one_mul] at e
    exact e
  have zero : d (p 1) (p 1) = 0 := by
    have e := radial 0 (pZero h)
    rw [c.exp_zero,map_zero,norm_zero] at e
    exact e
  let D : Gauge c K h := {
    compactK := compact
    span := span
    direct := direct
    F := fun g => d (p 1) (p g)
    nonneg := by
      intro g
      have e := triangle (p 1) (p g) (p 1)
      rw [zero,symm (p g) (p 1)] at e
      linarith
    inv := by
      intro g
      have e := move g 1
      rw [mul_one] at e
      exact e.symm.trans (symm _ _)
    subadd := by
      intro a b
      have e := triangle (p 1) (p a) (p (a*b))
      rw [move a (a*b),inv_mul_cancel_left] at e
      exact e
    vanish := by
      intro k hk
      have e : p 1 = p k := QuotientGroup.eq.mpr (by simpa using hk)
      exact (congrArg (d (p 1)) e.symm).trans zero
    radial := radial }
  have lift (n : ℕ) : ∃ a : G, p a = x n := Quotient.exists_rep (x n)
  choose a ha using lift
  have disp (γ : Γ) : ∃ R : ℝ, ∀ n, D.F ((a n)⁻¹ * ρ γ * a n) ≤ R := by
    obtain ⟨R,hR⟩ := bounded γ
    refine ⟨R,?_⟩
    intro n
    have e := hR n
    rw [← ha n,pm,move,← mul_assoc] at e
    exact e
  choose z hz hm using fun n => minimizingTranslate D ρ (a n)
  obtain ⟨R,hR⟩ := boundedMinimizersFixedClass D ρ red a z hz hm disp
  refine ⟨z,?_,?_⟩
  · intro n
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨γ,rfl⟩
    exact (hz n γ).symm
  · have cp : Continuous p := continuous_quotient_mk'
    have hc : IsCompact (p '' {g : G | D.F g ≤ R}) := (D.compactSublevel R).image cp
    have sub : Set.range (fun n => z n • x n) ⊆ p '' {g : G | D.F g ≤ R} := by
      rintro _ ⟨n,rfl⟩
      exact ⟨z n * a n,hR n,by simp only [← ha n,pm]⟩
    -- The radial sublevel is saturated, so its closedness descends to G/K.
    have closed : IsClosed (p '' {g : G | D.F g ≤ R}) := by
      have sat : p ⁻¹' (p '' {g : G | D.F g ≤ R}) = {g : G | D.F g ≤ R} := by
        ext g
        constructor
        · rintro ⟨u,hu,he⟩
          change d (p 1) (p g) ≤ R
          rw [← he]
          exact hu
        · intro hg
          exact ⟨g,hg,rfl⟩
      rw [← isOpen_compl_iff]
      change IsOpen (p ⁻¹' ((p '' {g : G | D.F g ≤ R})ᶜ))
      rw [Set.preimage_compl,sat]
      exact (D.compactSublevel R).isClosed.isOpen_compl
    exact hc.of_isClosed_subset isClosed_closure (closure_minimal sub closed)

end ComplexFiberBundle.Analysis.HarmonicMaps
end
