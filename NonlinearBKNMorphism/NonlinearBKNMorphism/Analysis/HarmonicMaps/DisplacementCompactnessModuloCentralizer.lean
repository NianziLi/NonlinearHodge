import NonlinearBKNMorphism.Analysis.HarmonicMaps.BoundedCartanConjugacy
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! G-harmonic metrics and Higgs bundles, proof of Theorem 5.16
(Donaldson and Corlette), bounded-displacement compactness step.

We use the symmetric-space distance on the actual quotient G/K, specified
by its invariant distance and the Cartan radial formula. The invariant
frame q identifies the tangent quotient with the real inner product
space V. The origin is the identity coset. No properness, choice of
minimizers, convexity estimate or first variation is assumed.

The adjoint interpolation and stable-length arguments in the preceding
modules give the bounded-conjugacy conclusion of the geodesic comparison.
The first variation below is taken at the origin after cancelling the
unused part of each minimizing segment. -/

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

namespace ComplexFiberBundle.Analysis.HarmonicMaps
open Cartan

variable {G : Type*} {E : Type*} {Γ : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [Group Γ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ExpChart G E} {K : Subgroup G} {h : TangentMetric c K V}

private def commutingSet (ρ : Γ →* G) : Set G := {z | ∀ γ, z * ρ γ = ρ γ * z}

private theorem commutingClosed (ρ : Γ →* G) : IsClosed (commutingSet ρ) := by
  have e : commutingSet ρ = ⋂ γ : Γ, {z : G | z * ρ γ = ρ γ * z} := by
    ext z
    simp only [commutingSet,Set.mem_setOf_eq,Set.mem_iInter]
  rw [e]
  exact isClosed_iInter fun γ => isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id)

private theorem minimizingTranslate (D : Gauge c K h) (ρ : Γ →* G) (x : G) :
    ∃ z ∈ commutingSet ρ, ∀ v ∈ commutingSet ρ, D.F (z*x) ≤ D.F (v*x) := by
  let S := ((fun u : G => u*x⁻¹) '' {u : G | D.F u ≤ D.F x}) ∩ commutingSet ρ
  have hc : IsCompact S := ((D.compactSublevel (D.F x)).image
    (continuous_id.mul continuous_const)).inter_right (commutingClosed ρ)
  have one : (1 : G) ∈ S := by
    refine ⟨⟨x,(le_rfl : D.F x ≤ D.F x),mul_inv_cancel x⟩,?_⟩
    intro γ
    rw [one_mul,mul_one]
  have cf : Continuous (fun z : G => D.F (z*x)) :=
    D.continuous.comp (continuous_id.mul continuous_const)
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn ⟨1,one⟩ cf.continuousOn
  refine ⟨z,hz.2,?_⟩
  intro v hv
  by_cases b : D.F (v*x) ≤ D.F x
  · have hv' : v ∈ S := ⟨⟨v*x,b,by simp only [mul_assoc,mul_inv_cancel,mul_one]⟩,hv⟩
    exact hm hv'
  · have e : D.F (z*x) ≤ D.F (1*x) := hm one
    rw [one_mul] at e
    exact e.trans (lt_of_not_ge b).le

private theorem expCentralizes (ρ : Γ →* G) (B : E)
    (fixed : ∀ γ, c.Ad (ρ γ) B = B) (s : ℝ) : c.exp (s • B) ∈ commutingSet ρ := by
  intro γ
  have e : ρ γ * c.exp (s • B) * (ρ γ)⁻¹ = c.exp (s • B) := by
    rw [← expAd c,adScale c,fixed]
  calc
    c.exp (s • B) * ρ γ = (ρ γ * c.exp (s • B) * (ρ γ)⁻¹) * ρ γ := by rw [e]
    _ = ρ γ * c.exp (s • B) := by group

/-- First variation for a limiting minimizing ray. The triangle inequality
cancels the tail of the long segment. The remaining short chord is
estimated using the differential of multiplication at the identity. -/
private theorem perpendicular (D : Gauge c K h) {X : ℕ → E} {A : E} {r : ℕ → ℝ}
    (hA : ‖h.q A‖ = 1) (hX : ∀ n, X n ∈ pSpace c K) (unit : ∀ n, ‖h.q (X n)‖ = 1)
    (tx : Tendsto X atTop (𝓝 A)) (tr : Tendsto r atTop atTop) (B : E)
    (low : ∀ n (s : ℝ), r n ≤ D.F (c.exp (s • B) * c.exp (r n • X n))) :
    inner ℝ (h.q A) (h.q B) = 0 := by
  have first (s : ℝ) : 1 ≤ ‖h.q (s • B + A)‖ := by
    apply D.tangent (s • B) A 1
    intro t ht _
    rw [mul_one]
    have cv : Tendsto (fun n => c.exp (t • X n)) atTop (𝓝 (c.exp (t • A))) :=
      ((expContinuous c).tendsto _).comp ((tendsto_const_nhds (x := t)).smul tx)
    have lim : Tendsto (fun n => D.F (c.exp (t • (s • B)) * c.exp (t • X n)))
        atTop (𝓝 (D.F (c.exp (t • (s • B)) * c.exp (t • A)))) :=
      (D.continuous.tendsto _).comp
        ((tendsto_const_nhds (x := c.exp (t • (s • B)))).mul cv)
    refine ge_of_tendsto lim ?_
    filter_upwards [tr.eventually (eventually_ge_atTop t)] with n hn
    have b := D.subadd (c.exp (t • (s • B)) * c.exp (t • X n))
      (c.exp ((r n - t) • X n))
    rw [mul_assoc,← c.exp_add,show t + (r n - t) = r n by ring,
      D.along _ (hX n),abs_of_nonneg (sub_nonneg.mpr hn),unit,mul_one] at b
    have l := low n (t*s)
    rw [← smul_smul] at l
    linarith
  let f := fun s : ℝ => h.q (s • B + A)
  have df : HasDerivAt f (h.q B) 0 :=
    h.q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((rayD B).add_const A)
  have hm : IsLocalMin (fun s => inner ℝ (f s) (f s)) 0 := by
    filter_upwards with s
    have e : f 0 = h.q A := by simp only [f,zero_smul,zero_add]
    simp only [e,real_inner_self_eq_norm_sq,hA]
    exact pow_le_pow_left₀ (by norm_num) (first s) 2
  have stat := hm.hasDerivAt_eq_zero (HasDerivAt.inner ℝ df df)
  have swap : inner ℝ (h.q B) (h.q A) = inner ℝ (h.q A) (h.q B) := real_inner_comm _ _
  simp only [f,zero_smul,zero_add] at stat
  linarith

private theorem boundedMinimizers (D : Gauge c K h) (ρ : Γ →* G)
    (red : ReductiveLieSubgroup c (groupZariskiClosure c (Set.range ρ)))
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
    reductiveRayCentralizerDirection c K D.compactK D.span D.direct h ρ red A hA ray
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
representation centralizer. The compact real form is expressed by its
real Lie algebra splitting. The reductivity predicate and tangent frame
are those of the verified ray-direction theorem. The distance arguments
are precisely symmetry, the triangle inequality, G-invariance and the
symmetric-space radial formula. The quotient carries its quotient topology. -/
theorem displacementCompactnessModuloCentralizer
    (c : ExpChart G E) (K : Subgroup G) (compact : IsCompact (K : Set G))
    (span : Spans c K) (direct : Direct c K) (h : TangentMetric c K V)
    (ρ : Γ →* G)
    (red : ReductiveLieSubgroup c (groupZariskiClosure c (Set.range ρ)))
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
  obtain ⟨R,hR⟩ := boundedMinimizers D ρ red a z hz hm disp
  refine ⟨z,?_,?_⟩
  · intro n
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨γ,rfl⟩
    first | exact (hz n γ).symm | exact hz n γ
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