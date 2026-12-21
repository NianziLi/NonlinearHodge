import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.OrderOfElement

open Filter
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-- Logarithmic absolute values of the torus coordinates in the finite
central product presentation of a complex reductive group. -/
noncomputable def logModulus {r : ℕ} (a : Torus r) : Fin r → ℝ :=
  fun j => Real.log ‖(a j : ℂ)‖

private lemma logModulus_fiber {r : ℕ} {S G : Type*} [Group S] [Group G]
    (q : Torus r × S →* G) (hfin : Finite q.ker)
    (a b : Torus r × S) (hab : q a = q b) :
    logModulus a.1 = logModulus b.1 := by
  letI : Finite q.ker := hfin
  letI : Fintype q.ker := Fintype.ofFinite q.ker
  let k : q.ker := ⟨a * b⁻¹, by
    change q (a * b⁻¹) = 1
    rw [map_mul, map_inv, hab, mul_inv_cancel]⟩
  have hk : (k.val : Torus r × S) ^ Fintype.card q.ker = 1 := by
    exact congrArg (fun x : q.ker => x.val)
      (show k ^ Fintype.card q.ker = (1 : q.ker) from pow_card_eq_one)
  funext j
  let χ : Torus r × S →* ℂ :=
    { toFun := fun x => (x.1 j : ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hn (x : Torus r × S) : χ x ≠ 0 := (x.1 j).ne_zero
  have he : (χ k.val) ^ Fintype.card q.ker = 1 := by
    rw [← map_pow, hk, map_one]
  have hl := congrArg (fun z : ℂ => Real.log ‖z‖) he
  change Real.log ‖χ k.val ^ Fintype.card q.ker‖ = Real.log ‖(1 : ℂ)‖ at hl
  rw [norm_pow, Real.log_pow, norm_one, Real.log_one] at hl
  have hcard : (Fintype.card q.ker : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hz : Real.log ‖χ k.val‖ = 0 := (mul_eq_zero.mp hl).resolve_left hcard
  have hkb : k.val * b = a := by
    change a * b⁻¹ * b = a
    rw [mul_assoc, inv_mul_cancel, mul_one]
  change Real.log ‖χ a‖ = Real.log ‖χ b‖
  calc
    Real.log ‖χ a‖ = Real.log ‖χ (k.val * b)‖ := by rw [hkb]
    _ = Real.log ‖χ b‖ := by
      rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hn k.val))
        (norm_ne_zero_iff.mpr (hn b)), hz, zero_add]

/-- In the Cartan decomposition argument for Proposition 5.28, the
noncompact central coordinates can be measured by logarithmic moduli.
The finite kernel makes these independent of the lift, and the local
quotient sections give continuity. This includes the rank-zero torus. -/
theorem existsContinuousLogModulus
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    {r : ℕ} (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q) :
    ∃ l : G → (Fin r → ℝ), Continuous l ∧
      ∀ a : Torus r × S, l (q a) = logModulus a.1 := by
  classical
  obtain ⟨hsur, hfin, _, Q, _, _, hb⟩ := hq
  let σ : G → Torus r × S := fun x => Classical.choose (hsur x)
  have hσ (x : G) : q (σ x) = x := Classical.choose_spec (hsur x)
  let l : G → (Fin r → ℝ) := fun x => logModulus (σ x).1
  have hl (a : Torus r × S) : l (q a) = logModulus a.1 :=
    logModulus_fiber q hfin (σ (q a)) a (hσ (q a))
  refine ⟨l, continuous_iff_continuousAt.mpr ?_, hl⟩
  intro x
  obtain ⟨a, rfl⟩ := hsur x
  obtain ⟨p, hp⟩ := hb a
  unfold QuotientBranch at hp
  obtain ⟨_, ht, _, hr, _⟩ := hp
  have hc : ContinuousAt (fun g : G => logModulus (p g).1) (q a) := by
    apply continuousAt_pi.mpr
    intro j
    have hj : ContinuousAt (fun g : G => torusVec (p g).1 j) (q a) :=
      (continuous_apply j).continuousAt.comp ht.continuousAt
    have hn : torusVec (p (q a)).1 j ≠ 0 := ((p (q a)).1 j).ne_zero
    exact hj.norm.log (norm_ne_zero_iff.mpr hn)
  apply hc.congr
  filter_upwards [hr] with g hg
  exact (hl (p g)).symm.trans (congrArg l hg)

end ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

namespace ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

noncomputable section

/-- The exponential on the torus factor in the central product presentation
used for the Cartan decomposition in the proof of Proposition 5.28. -/
def torusExp {r : ℕ} (u : Vec r) : Torus r :=
  fun j => Units.mk0 (Complex.exp (u j)) (Complex.exp_ne_zero _)

lemma torusExp_zero {r : ℕ} : torusExp (0 : Vec r) = 1 := by
  funext j
  apply Units.ext
  change Complex.exp 0 = 1
  exact Complex.exp_zero

lemma torusExp_add {r : ℕ} (u v : Vec r) :
    torusExp (u + v) = torusExp u * torusExp v := by
  funext j
  apply Units.ext
  change Complex.exp (u j + v j) = Complex.exp (u j) * Complex.exp (v j)
  exact Complex.exp_add _ _

lemma logModulus_torusExp {r : ℕ} (u : Vec r) :
    logModulus (torusExp u) = fun j => (u j).re := by
  funext j
  change Real.log ‖Complex.exp (u j)‖ = (u j).re
  rw [Complex.norm_exp, Real.log_exp]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    {r : ℕ}

def torusParam (q : Torus r × S →* G) (u : Vec r) : G :=
  q (torusExp u, 1)

lemma torusParam_mdifferentiable (q : Torus r × S →* G)
    (hq : FiniteCentralQuotient E F q) :
    MDifferentiable 𝓘(ℂ,Vec r) 𝓘(ℂ,E) (torusParam q) := by
  obtain ⟨_, _, _, Q, he, hQ, _⟩ := hq
  let f : Vec r → Vec r := fun u j => Complex.exp (u j)
  have hf : MDifferentiable 𝓘(ℂ,Vec r) 𝓘(ℂ,Vec r) f := by
    intro u
    rw [mdifferentiableAt_iff_differentiableAt]
    apply differentiableAt_pi.mpr
    intro j
    let π : Vec r →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hπ : DifferentiableAt ℂ π u := π.differentiableAt
    have h := (Complex.hasDerivAt_exp (π u)).differentiableAt.comp u hπ
    exact h
  have hk : MDifferentiable 𝓘(ℂ,Vec r) 𝓘(ℂ,F) (fun _ : Vec r => (1 : S)) :=
    mdifferentiable_const
  have hp : MDifferentiable 𝓘(ℂ,Vec r) ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F)))
      (fun u : Vec r => (f u, (1 : S))) := fun u => (hf u).prodMk (hk u)
  have eq : torusParam q = Q ∘ (fun u : Vec r => (f u, (1 : S))) := by
    funext u
    exact (he (torusExp u, 1)).symm
  rw [eq]
  intro u
  exact (hQ (torusExp u, 1)).comp u (hp u)

def torusLine (q : Torus r × S →* G) (u : Vec r) : ℂ →+ Additive G where
  toFun z := Additive.ofMul (torusParam q (z • u))
  map_zero' := by
    change q (torusExp ((0 : ℂ) • u), (1 : S)) = 1
    rw [zero_smul, torusExp_zero]
    exact map_one q
  map_add' z w := by
    change q (torusExp ((z + w) • u), (1 : S)) =
      q (torusExp (z • u), 1) * q (torusExp (w • u), 1)
    rw [add_smul, torusExp_add, ← map_mul]
    change q (torusExp (z • u) * torusExp (w • u), (1 : S)) =
      q (torusExp (z • u) * torusExp (w • u), (1 : S) * 1)
    rw [one_mul]

/-- The quotient of the coordinate exponential gives an actual holomorphic
one-parameter subgroup. Its velocity is the differential of the torus
parametrization, including when the torus has rank zero. -/
theorem torusLine_generates (q : Torus r × S →* G)
    (hq : FiniteCentralQuotient E F q) (u : Vec r) :
    Generates E G (chartD (Vec r) E (torusParam q) 0 u) (torusLine q u) := by
  let A : ℂ →L[ℂ] Vec r := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  have hA : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,Vec r) A := by
    intro z
    rw [mdifferentiableAt_iff_differentiableAt]
    exact A.differentiableAt
  have hd := torusParam_mdifferentiable q hq
  have he : evalLine (torusLine q u) = torusParam q ∘ A := rfl
  unfold Generates
  rw [he]
  refine ⟨hd.comp hA, ?_⟩
  have hc : chartD ℂ E (torusParam q ∘ A) 0 1 =
      chartD (Vec r) E (torusParam q) (A 0) (chartD ℂ (Vec r) A 0 1) := by
    unfold chartD
    rw [mfderiv_comp 0 (hd (A 0)) (hA 0)]
    rfl
  have ha : chartD ℂ (Vec r) A 0 1 = u := by
    unfold chartD
    rw [mfderiv_eq_fderiv, A.fderiv]
    change (1 : ℂ) • u = u
    exact one_smul _ _
  rw [hc, map_zero, ha]

end

end ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

namespace ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    {r : ℕ}

/-- The real-time compact subgroup condition and the imaginary-time
compact target condition in the torus coordinates. -/
def torusParameters (q : Torus r × S →* G) (L : Subgroup G) (B : Set G) :
    Set (Vec r) :=
  {u | (∀ t : ℝ, torusParam q ((t : ℂ) • u) ∈ L) ∧
    torusParam q (Complex.I • u) ∈ B}

/-- For the central part of the Cartan argument in Proposition 5.28,
the logarithmic moduli at times 1 and i recover both real coordinates
of the parameter. Compactness follows also in torus rank zero. -/
theorem isCompact_torusParameters [T2Space G]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsCompact (L : Set G))
    (B : Set G) (hB : IsCompact B) :
    IsCompact (torusParameters q L B) := by
  obtain ⟨l, hl, hqlog⟩ := existsContinuousLogModulus q hq
  let combine : (Fin r → ℝ) × (Fin r → ℝ) → Vec r :=
    fun p j => (p.1 j : ℂ) - Complex.I * (p.2 j : ℂ)
  have hcombine : Continuous combine := by
    apply continuous_pi
    intro j
    exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)).sub
      (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)))
  have hcompact := ((hL.image hl).prod (hB.image hl)).image hcombine
  have hparam : Continuous (torusParam q) :=
    (torusParam_mdifferentiable q hq).continuous
  have htime (z : ℂ) : Continuous (fun u : Vec r => torusParam q (z • u)) := by
    have hsm : Continuous (fun u : Vec r => z • u) :=
      (continuous_const : Continuous (fun _ : Vec r => z)).smul
        (continuous_id : Continuous (id : Vec r → Vec r))
    exact hparam.comp hsm
  have hclosed : IsClosed (torusParameters q L B) := by
    unfold torusParameters
    rw [Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun t => ?_) ?_
    · exact hL.isClosed.preimage (htime (t : ℂ))
    · exact hB.isClosed.preimage (htime Complex.I)
  apply hcompact.of_isClosed_subset hclosed
  intro u hu
  have hu1 : torusParam q u ∈ L := by
    simpa only [Complex.ofReal_one, one_smul] using hu.1 1
  refine ⟨(l (torusParam q u), l (torusParam q (Complex.I • u))),
    ⟨⟨torusParam q u, hu1, rfl⟩, ⟨torusParam q (Complex.I • u), hu.2, rfl⟩⟩, ?_⟩
  simp only [torusParam, hqlog, logModulus_torusExp]
  funext j
  apply Complex.ext <;>
    simp [combine, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]

/-- The compact set of central velocities obtained from the torus
parameters consists of genuine subgroup velocities with the prescribed
imaginary exponential in B. The exponential uses the graph convention
of CentralCompactImaginaryReturn. -/
theorem compactTorusVelocities [T2Space G]
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    (L : Subgroup G) (hL : IsCompact (L : Set G))
    (B : Set G) (hB : IsCompact B) :
    IsCompact (centralLie E G ∩
      (chartD (Vec r) E (torusParam q) 0) '' torusParameters q L B) ∧
    (centralLie E G ∩
      (chartD (Vec r) E (torusParam q) 0) '' torusParameters q L B) ⊆
      {Z : E | Z ∈ subgroupLie E G L ∩ centralLie E G ∧
        ∃ y : G, ExpGraph E G (Complex.I • Z) y ∧ y ∈ B} := by
  have hc : IsClosed (centralLie E G) := by
    unfold centralLie
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro g
    exact isClosed_eq (chartD E E (fun x : G => x * g) 1).continuous
      (chartD E E (fun x : G => g * x) 1).continuous
  have hi := (isCompact_torusParameters q hq L hL B hB).image
    (chartD (Vec r) E (torusParam q) 0).continuous
  refine ⟨hi.of_isClosed_subset (hc.inter hi.isClosed) Set.inter_subset_right, ?_⟩
  rintro Z ⟨hz, u, hu, rfl⟩
  have hd := torusLine_generates q hq (Complex.I • u)
  rw [map_smul] at hd
  refine ⟨⟨⟨torusLine q u, torusLine_generates q hq u, hu.1⟩, hz⟩,
    torusParam q (Complex.I • u), ⟨torusLine q (Complex.I • u), hd, ?_⟩, hu.2⟩
  change torusParam q ((1 : ℂ) • (Complex.I • u)) = torusParam q (Complex.I • u)
  rw [one_smul]

end

end ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

namespace ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    {r : ℕ}

private lemma composeVelocity
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {P : Type*} [TopologicalSpace P] [ChartedSpace D P]
    {f : G → S} {k : S → P} (x : G)
    (hk : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,D) k (f x))
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) (v : E) :
    chartD E D (k ∘ f) x v = chartD F D k (f x) (chartD E F f x v) := by
  unfold chartD
  rw [mfderiv_comp x hk hf]
  rfl

private lemma translations (hm : HolMul E G) (b : G) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => b * x) ∧
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => x * b) := by
  have hi : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => x) := mdifferentiable_id
  have hb : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun _ : G => b) := mdifferentiable_const
  have hl : MDifferentiable 𝓘(ℂ,E) ((𝓘(ℂ,E)).prod (𝓘(ℂ,E)))
      (fun x : G => (b,x)) := fun x => (hb x).prodMk (hi x)
  have hr : MDifferentiable 𝓘(ℂ,E) ((𝓘(ℂ,E)).prod (𝓘(ℂ,E)))
      (fun x : G => (x,b)) := fun x => (hi x).prodMk (hb x)
  unfold HolMul at hm
  exact ⟨hm.comp hl, hm.comp hr⟩

/-- The differential of the semisimple coordinate of a local quotient
section kills central velocities. Conjugating the lift intertwines the
two adjoint actions as germs at the identity. -/
private lemma semisimpleCoordinateZero
    (hm : HolMul E G) (hmS : HolMul F S) (hss : Semisimple F S)
    (q : Torus r × S →* G) (Q : Vec r × S → G) (p : G → Torus r × S)
    (he : ∀ a : Torus r × S, Q (asPoint a) = q a)
    (hp : p 1 = 1)
    (ht : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r)
      (fun x : G => torusVec (p x).1) 1)
    (hs : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (fun x : G => (p x).2) 1)
    (hr : ∀ᶠ x in 𝓝 (1 : G), q (p x) = x)
    (hl : ∀ᶠ y in 𝓝 (asPoint (1 : Torus r × S)), asPoint (p (Q y)) = y)
    {Z : E} (hz : Z ∈ centralLie E G) :
    chartD E F (fun x : G => (p x).2) 1 Z = 0 := by
  let t : G → Vec r := fun x => torusVec (p x).1
  let s : G → S := fun x => (p x).2
  have hs1 : s 1 = 1 := by
    change (p 1).2 = 1
    rw [hp]
    rfl
  have ds : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) s 1 := hs
  let W := adjointFixed F S
  have hmem : chartD E F s 1 Z ∈ W := by
    intro a
    let b : G := q (1,a)
    let k : G → S := fun x => s (x * b⁻¹)
    let l : G → G := fun x => b * x
    let v : G → G := fun x => x * b
    have dl : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) l := (translations hm b).1
    have dv : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) v := (translations hm b).2
    have dk : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) k b := by
      have d : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) s (b * b⁻¹) := by
        rw [mul_inv_cancel]
        exact ds
      change MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F)
        (s ∘ (fun x : G => x * b⁻¹)) b
      exact d.comp b ((translations hm b⁻¹).2 b)
    have el : l 1 = b := mul_one b
    have ev : v 1 = b := one_mul b
    have dkl : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) k (l 1) := by rw [el]; exact dk
    have dkv : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) k (v 1) := by rw [ev]; exact dk
    have hkv : k ∘ v = s := by
      funext x
      change s (x * b * b⁻¹) = s x
      rw [mul_assoc, mul_inv_cancel, mul_one]
    have hcentral : chartD E F (k ∘ l) 1 Z = chartD E F s 1 Z := by
      have hv : chartD E F (k ∘ l) 1 Z = chartD E F (k ∘ v) 1 Z := by
        rw [composeVelocity (1 : G) dkl (dl 1) Z,
          composeVelocity (1 : G) dkv (dv 1) Z, el, ev]
        have h : chartD E E v 1 Z = chartD E E l 1 Z := hz b
        rw [h]
      rw [hkv] at hv
      exact hv
    have da : MDifferentiable 𝓘(ℂ,F) 𝓘(ℂ,F) (conjBy a) :=
      (translations hmS a⁻¹).2.comp (translations hmS a).1
    have hlim : Tendsto (fun x : G => (t x, conjBy a (s x))) (𝓝 1)
        (𝓝 (asPoint (1 : Torus r × S))) := by
      have hbase : (t 1, conjBy a (s 1)) = asPoint (1 : Torus r × S) := by
        rw [hs1]
        unfold conjBy
        rw [mul_one, mul_inv_cancel]
        change (torusVec (p 1).1, (1 : S)) = _
        rw [hp]
        rfl
      rw [← hbase]
      exact ht.continuousAt.prodMk ((da (s 1)).continuousAt.comp ds.continuousAt)
    have hgerm : (k ∘ l) =ᶠ[𝓝 (1 : G)] (conjBy a ∘ s) := by
      filter_upwards [hlim.eventually hl, hr] with x hx hxq
      have pair : ((p x).1, conjBy a ((p x).2)) =
          ((1 : Torus r),a) * p x * ((1 : Torus r),a)⁻¹ := by
        apply Prod.ext
        · change (p x).1 = 1 * (p x).1 * (1 : Torus r)⁻¹
          rw [one_mul, inv_one, mul_one]
        · rfl
      have hform : Q (t x, conjBy a (s x)) = b * x * b⁻¹ := by
        calc
          _ = q ((p x).1, conjBy a ((p x).2)) := he ((p x).1, conjBy a ((p x).2))
          _ = _ := by rw [pair, map_mul, map_mul, map_inv, hxq]
      have h₂ := congrArg (fun w : Vec r × S => w.2) hx
      change s (Q (t x, conjBy a (s x))) = conjBy a (s x) at h₂
      rw [hform] at h₂
      exact h₂
    have hd : chartD E F (k ∘ l) 1 = chartD E F (conjBy a ∘ s) 1 := by
      unfold chartD
      exact hgerm.mfderiv_eq
    rw [hd, composeVelocity (1 : G) (da (s 1)) ds Z, hs1] at hcentral
    exact hcentral
  have hb (x y : F) (hy : y ∈ W) : groupBracket F S x y = 0 := by
    have e : (fun g : S => chartD F F (conjBy g) 1 y) = fun _ : S => y :=
      funext (fun g => hy g)
    unfold groupBracket
    rw [e]
    unfold chartD
    rw [mfderiv_const] <;> rfl
  have hW : W = ⊥ := by
    unfold Semisimple at hss
    refine hss W ?_ ?_
    · intro x y hy
      rw [hb x y hy]
      exact W.zero_mem
    · refine ⟨1, ?_⟩
      change derivedStep F S W = ⊥
      refine le_antisymm ?_ bot_le
      unfold derivedStep
      apply Submodule.span_le.mpr
      rintro z ⟨x, _, y, hy, hz'⟩
      rw [← hz', hb x y hy] <;> exact (⊥ : Submodule ℂ F).zero_mem
  rw [hW] at hmem
  simpa only [Submodule.mem_bot] using hmem

/-- The coordinatewise complex exponential has identity differential at zero. -/
private lemma coordinateExpDerivative (u : Vec r) :
    chartD (Vec r) (Vec r) (fun x : Vec r => fun j => Complex.exp (x j)) 0 u = u := by
  let f : Vec r → Vec r := fun x j => Complex.exp (x j)
  have hf : DifferentiableAt ℂ f 0 := by
    apply differentiableAt_pi.mpr
    intro j
    let π : Vec r →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hπ : DifferentiableAt ℂ π 0 := π.differentiableAt
    exact (Complex.hasDerivAt_exp (π 0)).differentiableAt.comp (0 : Vec r) hπ
  change chartD (Vec r) (Vec r) f 0 u = u
  unfold chartD
  rw [mfderiv_eq_fderiv]
  funext j
  let π : Vec r →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have h₁ := π.hasFDerivAt.comp (0 : Vec r) hf.hasFDerivAt
  have h₂ := (Complex.hasDerivAt_exp (π 0)).hasFDerivAt.comp (0 : Vec r) π.hasFDerivAt
  have e := DFunLike.congr_fun (h₁.unique h₂) u
  change fderiv ℂ f 0 u j = π u • Complex.exp (π 0) at e
  rw [map_zero, Complex.exp_zero, smul_eq_mul, mul_one] at e
  exact e

/-- In the finite central product convention of CentralCompactImaginaryReturn,
every central velocity comes from the torus. This describes the central
directions needed in the Cartan argument for Proposition 5.28. -/
theorem centralVelocityInTorus
    (hm : HolMul E G) (hmS : HolMul F S) (hss : Semisimple F S)
    (q : Torus r × S →* G) (hq : FiniteCentralQuotient E F q)
    {Z : E} (hz : Z ∈ centralLie E G) :
    ∃ u : Vec r, chartD (Vec r) E (torusParam q) 0 u = Z := by
  obtain ⟨_, _, _, Q, he, hQ, hb⟩ := hq
  obtain ⟨p, hp'⟩ := hb (1 : Torus r × S)
  unfold QuotientBranch at hp'
  rw [map_one] at hp'
  obtain ⟨hp, ht, hs, hr, hl⟩ := hp'
  let t : G → Vec r := fun x => torusVec (p x).1
  let s : G → S := fun x => (p x).2
  have ht1 : t 1 = 1 := by
    change torusVec (p 1).1 = 1
    rw [hp]
    rfl
  have hs1 : s 1 = 1 := by
    change (p 1).2 = 1
    rw [hp]
    rfl
  have hs0 : chartD E F s 1 Z = 0 :=
    semisimpleCoordinateZero hm hmS hss q Q p he hp ht hs hr hl hz
  have dt : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r) t 1 := ht
  have ds : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) s 1 := hs
  have dQ : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (t 1,s 1) := by
    rw [ht1, hs1]
    exact hQ (1 : Torus r × S)
  have hsec : (Q ∘ (fun x : G => (t x,s x))) =ᶠ[𝓝 (1 : G)] id := by
    filter_upwards [hr] with x hx
    exact (he (p x)).trans hx
  have hD : chartD E E (Q ∘ (fun x : G => (t x,s x))) 1 =
      chartD E E (id : G → G) 1 := by
    unfold chartD
    exact hsec.mfderiv_eq
  have h := DFunLike.congr_fun hD Z
  unfold chartD at h
  rw [mfderiv_comp (1 : G) dQ (dt.prodMk ds), mfderiv_prodMk dt ds, mfderiv_id] at h
  change mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (t 1,s 1)
    (chartD E (Vec r) t 1 Z, chartD E F s 1 Z) = Z at h
  rw [ht1, hs1, hs0] at h
  let u := chartD E (Vec r) t 1 Z
  refine ⟨u, ?_⟩
  let f : Vec r → Vec r := fun x j => Complex.exp (x j)
  have hf : MDifferentiableAt 𝓘(ℂ,Vec r) 𝓘(ℂ,Vec r) f 0 := by
    rw [mdifferentiableAt_iff_differentiableAt]
    apply differentiableAt_pi.mpr
    intro j
    let π : Vec r →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hπ : DifferentiableAt ℂ π 0 := π.differentiableAt
    exact (Complex.hasDerivAt_exp (π 0)).differentiableAt.comp (0 : Vec r) hπ
  have hf0 : f 0 = 1 := by
    funext j
    exact Complex.exp_zero
  have hk : MDifferentiableAt 𝓘(ℂ,Vec r) 𝓘(ℂ,F) (fun _ : Vec r => (1 : S)) 0 :=
    mdifferentiable_const 0
  have dQ' : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (f 0, (1 : S)) := by
    rw [hf0]
    exact hQ (1 : Torus r × S)
  have ep : torusParam q = Q ∘ (fun x : Vec r => (f x, (1 : S))) := by
    funext x
    exact (he (torusExp x,1)).symm
  have df : chartD (Vec r) (Vec r) f 0 u = u := coordinateExpDerivative u
  rw [ep]
  unfold chartD
  rw [mfderiv_comp (0 : Vec r) dQ' (hf.prodMk hk), mfderiv_prodMk hf hk]
  change mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (f 0, (1 : S))
    (chartD (Vec r) (Vec r) f 0 u,
      mfderiv 𝓘(ℂ,Vec r) 𝓘(ℂ,F) (fun _ : Vec r => (1 : S)) 0 u) = Z
  rw [hf0, df, mfderiv_const]
  exact h

end

end ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

namespace ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

open ChartedSpace IsManifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

private lemma lineAtZero (c : ℂ →+ Additive G) : evalLine c 0 = 1 :=
  congrArg (fun x : Additive G => x.toMul) (map_zero c)

private lemma lineAtSum (c : ℂ →+ Additive G) (z w : ℂ) :
    evalLine c (z + w) = evalLine c z * evalLine c w :=
  congrArg (fun x : Additive G => x.toMul) (map_add c z w)

/-- A holomorphic curve of zero velocity is constant. Work in a chart
about its initial value and use connectedness of the complex plane. -/
private lemma constantOfZeroVelocity [T2Space G] [IsManifold 𝓘(ℂ,E) ∞ G]
    (f : ℂ → G) (df : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) f)
    (hf : ∀ z : ℂ, chartD ℂ E f z 1 = 0) (z : ℂ) : f z = f 0 := by
  let U := (chartAt E (f 0)).source
  let p : G → E := extChartAt 𝓘(ℂ,E) (f 0)
  have h0 : f 0 ∈ U := mem_chart_source E (f 0)
  have hU : IsOpen (f ⁻¹' U) :=
    (chartAt E (f 0)).open_source.preimage df.continuous
  have dp (x : ℂ) (hx : x ∈ f ⁻¹' U) :
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) p (f x) :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℂ,E)) (x := f 0) hx
  have dh (x : ℂ) (hx : x ∈ f ⁻¹' U) :
      DifferentiableAt ℂ (p ∘ f) x := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact (dp x hx).comp x (df x)
  have hd : DifferentiableOn ℂ (p ∘ f) (f ⁻¹' U) :=
    fun x hx => (dh x hx).differentiableWithinAt
  have hz : Set.EqOn (deriv (p ∘ f)) 0 (f ⁻¹' U) := by
    intro x hx
    have h : chartD ℂ E (p ∘ f) x 1 =
        chartD E E p (f x) (chartD ℂ E f x 1) := by
      unfold chartD
      rw [mfderiv_comp x (dp x hx) (df x)]
      rfl
    rw [hf x, map_zero] at h
    unfold chartD at h
    rw [mfderiv_eq_fderiv] at h
    exact h
  have ho : IsOpen (f ⁻¹' {f 0}) := by
    have he : f ⁻¹' {f 0} = (f ⁻¹' U) ∩ (p ∘ f) ⁻¹' {p (f 0)} := by
      ext x
      change f x = f 0 ↔ f x ∈ U ∧ p (f x) = p (f 0)
      constructor
      · intro h
        rw [h]
        exact ⟨h0, rfl⟩
      · rintro ⟨hx, he⟩
        exact (chartAt E (f 0)).injOn hx h0 he
    rw [he]
    exact hU.isOpen_inter_preimage_of_deriv_eq_zero hd hz {p (f 0)}
  have hc : IsClosed (f ⁻¹' {f 0}) := isClosed_singleton.preimage df.continuous
  have hcl : IsClopen (f ⁻¹' {f 0}) := by
    constructor <;> assumption
  have hall : f ⁻¹' {f 0} = Set.univ := hcl.eq_univ ⟨0, rfl⟩
  change z ∈ f ⁻¹' {f 0}
  rw [hall]
  exact Set.mem_univ z

/-- Uniqueness of the one-parameter subgroup in the exponential graph
used in the Cartan argument of Proposition 5.28. The quotient of two
lines with the same initial velocity has zero velocity at zero, and
translation propagates this equality to every complex time. -/
theorem generatingLinesUnique [T2Space G] [IsManifold 𝓘(ℂ,E) ∞ G]
    (hm : HolMul E G)
    (hi : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun g : G => g⁻¹))
    {Z : E} {c d : ℂ →+ Additive G}
    (hc : Generates E G Z c) (hd : Generates E G Z d) (z : ℂ) :
    evalLine c z = evalLine d z := by
  let m : G × G → G := fun a => a.1 * a.2
  let v : ℂ → G := fun t => (evalLine d t)⁻¹
  let f : ℂ → G := fun t => evalLine c t * v t
  have dm : MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m := hm
  have dv : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) v := hi.comp hd.1
  have df : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) f := by
    have hp : MDifferentiable 𝓘(ℂ,ℂ) ((𝓘(ℂ,E)).prod (𝓘(ℂ,E)))
        (fun t => (evalLine c t, v t)) := fun t => (hc.1 t).prodMk (dv t)
    exact dm.comp hp
  have hvel (a : ℂ →+ Additive G) (ha : Generates E G Z a) :
      chartD ℂ E (m ∘ (fun t => (evalLine a t, v t))) 0 1 =
        mfderiv ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m (1, v 0)
          (Z, chartD ℂ E v 0 1) := by
    unfold chartD
    rw [mfderiv_comp (0 : ℂ) (dm (evalLine a 0, v 0))
      ((ha.1 0).prodMk (dv 0)), mfderiv_prodMk (ha.1 0) (dv 0)]
    change mfderiv ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) m (evalLine a 0, v 0)
      (chartD ℂ E (evalLine a) 0 1, chartD ℂ E v 0 1) = _
    rw [lineAtZero, ha.2] <;> rfl
  have hzero : chartD ℂ E f 0 1 = 0 := by
    have h := (hvel c hc).trans (hvel d hd).symm
    have he : m ∘ (fun t => (evalLine d t, v t)) = fun _ : ℂ => (1 : G) := by
      funext t
      exact mul_inv_cancel (evalLine d t)
    rw [he] at h
    refine h.trans ?_
    unfold chartD
    rw [mfderiv_const] <;> rfl
  have hall (w : ℂ) : chartD ℂ E f w 1 = 0 := by
    let T : ℂ → ℂ := fun t => w + t
    let k : G → G := fun x => evalLine c w * x * (evalLine d w)⁻¹
    have dk : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) k :=
      (translations hm (evalLine d w)⁻¹).2.comp (translations hm (evalLine c w)).1
    have ht : HasDerivAt T 1 0 := (hasDerivAt_id' (0 : ℂ)).const_add w
    have dt : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) T 0 := by
      rw [mdifferentiableAt_iff_differentiableAt]
      exact ht.differentiableAt
    have ht0 : T 0 = w := add_zero w
    have ht1 : chartD ℂ ℂ T 0 1 = 1 := by
      unfold chartD
      rw [mfderiv_eq_fderiv, ht.hasFDerivAt.fderiv]
      change (1 : ℂ) • (1 : ℂ) = 1
      exact one_smul _ _
    have he : f ∘ T = k ∘ f := by
      funext t
      change evalLine c (w + t) * (evalLine d (w + t))⁻¹ =
        evalLine c w * (evalLine c t * (evalLine d t)⁻¹) * (evalLine d w)⁻¹
      rw [lineAtSum, lineAtSum, mul_inv_rev]
      simp only [mul_assoc]
    have h₁ : chartD ℂ E (f ∘ T) 0 1 =
        chartD ℂ E f (T 0) (chartD ℂ ℂ T 0 1) := by
      unfold chartD
      rw [mfderiv_comp (0 : ℂ) (df (T 0)) dt]
      rfl
    have h₂ : chartD ℂ E (k ∘ f) 0 1 =
        chartD E E k (f 0) (chartD ℂ E f 0 1) := by
      unfold chartD
      rw [mfderiv_comp (0 : ℂ) (dk (f 0)) (df 0)]
      rfl
    rw [he, h₂, hzero, map_zero, ht0, ht1] at h₁
    exact h₁.symm
  have h := constantOfZeroVelocity f df hall z
  change evalLine c z * (evalLine d z)⁻¹ = evalLine c 0 * (evalLine d 0)⁻¹ at h
  rw [lineAtZero, lineAtZero, inv_one, one_mul] at h
  exact mul_inv_eq_one.mp h

end

end ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

namespace ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

open TopologicalSpace

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G]
    [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) ∞ G]

/-- The compact central directions in the Cartan argument for Proposition
5.28, viewed in the ambient Lie algebra. The finite central product
presentation supplies torus coordinates for every central velocity.
Uniqueness of generating lines identifies both exponential conditions
with the corresponding conditions on these coordinates. -/
theorem compactCentralSet
    (hG : IsComplexReductive E G) (L : Subgroup G)
    (hL : IsMaximalCompact L) (B : Set G) (hB : IsCompact B) :
    IsCompact {Z : E | Z ∈ subgroupLie E G L ∩ centralLie E G ∧
      ∃ y : G, ExpGraph E G (Complex.I • Z) y ∧ y ∈ B} := by
  obtain ⟨hm, hi, r, n, S, gs, ts, hS⟩ := hG
  letI : Group S := gs
  letI : TopologicalSpace S := ts
  obtain ⟨cs, hS'⟩ := hS
  letI : ChartedSpace (Vec n) S := cs
  obtain ⟨_, _, _, hmS, _, hss, q, hq⟩ := hS'
  have hp := compactTorusVelocities (E := E) (F := Vec n) q hq L hL.1 B hB
  have hsub : {Z : E | Z ∈ subgroupLie E G L ∩ centralLie E G ∧
      ∃ y : G, ExpGraph E G (Complex.I • Z) y ∧ y ∈ B} ⊆
      centralLie E G ∩
        (chartD (Vec r) E (torusParam q) 0) '' torusParameters q L B := by
    rintro Z ⟨⟨⟨c, hc, hreal⟩, hz⟩, y, ⟨d, hd, hy⟩, hyB⟩
    obtain ⟨u, hu⟩ := centralVelocityInTorus hm hmS hss q hq hz
    have hgen := torusLine_generates q hq u
    rw [hu] at hgen
    have higen := torusLine_generates q hq (Complex.I • u)
    rw [map_smul, hu] at higen
    refine ⟨hz, u, ⟨?_, ?_⟩, hu⟩
    · intro t
      change evalLine (torusLine q u) (t : ℂ) ∈ L
      rw [generatingLinesUnique hm hi hgen hc (t : ℂ)]
      exact hreal t
    · have e := (generatingLinesUnique hm hi higen hd 1).trans hy
      change torusParam q ((1 : ℂ) • (Complex.I • u)) = y at e
      rw [one_smul] at e
      rw [e]
      exact hyB
  rw [Set.Subset.antisymm hsub hp.2]
  exact hp.1

/-- Properness of the imaginary exponential on the compact central
Lie directions, used in the Cartan decomposition step of Proposition
5.28. Compactness is in the induced topology on V = Lie(L) ∩ z(g).
The exponential is expressed by the one-parameter subgroup graph of
CentralCompactImaginaryReturn. -/
theorem properCentralImaginaryExponential
    (hG : IsComplexReductive E G) (L : Subgroup G)
    (hL : IsMaximalCompact L) (B : Set G) (hB : IsCompact B) :
    IsCompact {Z : ↥(subgroupLie E G L ∩ centralLie E G) |
      ∃ y : G, ExpGraph E G (Complex.I • Z.val) y ∧ y ∈ B} := by
  let A : Set E := {Z : E | Z ∈ subgroupLie E G L ∩ centralLie E G ∧
    ∃ y : G, ExpGraph E G (Complex.I • Z) y ∧ y ∈ B}
  have hA : IsCompact A := compactCentralSet hG L hL B hB
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let f : A → ↥(subgroupLie E G L ∩ centralLie E G) :=
    fun z => ⟨z.val, z.property.1⟩
  have hf : Continuous f :=
    (continuous_subtype_val : Continuous (fun z : A => z.val)).subtype_mk
      (fun z => z.property.1)
  have he : {Z : ↥(subgroupLie E G L ∩ centralLie E G) |
      ∃ y : G, ExpGraph E G (Complex.I • Z.val) y ∧ y ∈ B} = Set.range f := by
    apply Set.ext
    intro z
    constructor
    · intro hz
      exact ⟨⟨z.val, z.property, hz⟩, Subtype.ext rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.property.2
  rw [he]
  exact isCompact_range hf

end ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential
