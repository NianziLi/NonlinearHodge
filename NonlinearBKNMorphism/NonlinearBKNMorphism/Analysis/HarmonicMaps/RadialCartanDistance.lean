import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanExponentialCalculus

/-! The radial distance formula on G/K, used in the proof of Theorem 5.16.
A short broken geodesic minimizing the sum of squared step lengths is
straight. This gives global Cartan representatives and compact sublevels
without assuming a properness or a polar decomposition theorem. -/

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Cartan

variable {G : Type*} {E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ExpChart G E} {K : Subgroup G} {h : TangentMetric c K V}

def imaginary (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : E →L[ℝ] E :=
  (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

theorem pIff (h : TangentMetric c K V) (x : E) :
    x ∈ pSpace c K ↔ h.q (Complex.I • x) = 0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, (h.kernel y).mpr hy, neg_zero]
  · intro hx
    refine ⟨-(Complex.I • x), (h.kernel _).mp ?_, ?_⟩
    · rw [map_neg, hx, neg_zero]
    · change Complex.I • (-(Complex.I • x)) = x
      rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

theorem pZero (h : TangentMetric c K V) : (0 : E) ∈ pSpace c K := by
  rw [pIff h, smul_zero, map_zero]

theorem pScale {x : E} (hx : x ∈ pSpace c K) (t : ℝ) : t • x ∈ pSpace c K := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨t • y, ?_, (imaginary E).map_smul t y⟩
  intro s
  rw [smul_smul]
  exact hy (s*t)

theorem pSub (h : TangentMetric c K V) {x y : E}
    (hx : x ∈ pSpace c K) (hy : y ∈ pSpace c K) : x-y ∈ pSpace c K := by
  rw [pIff h, smul_sub, map_sub, (pIff h x).mp hx, (pIff h y).mp hy, sub_self]

def pBall (h : TangentMetric c K V) (R : ℝ) : Set E :=
  {x | x ∈ pSpace c K ∧ ‖h.q x‖ ≤ R}

/-- The length of g is its displacement of the identity coset. All the
fields below are obtained from the given distance and the compact real
form in the main theorem. -/
structure Gauge (c : ExpChart G E) (K : Subgroup G) (h : TangentMetric c K V) where
  compactK : IsCompact (K : Set G)
  span : Spans c K
  direct : Direct c K
  F : G → ℝ
  nonneg : ∀ g, 0 ≤ F g
  inv : ∀ g, F g⁻¹ = F g
  subadd : ∀ a b, F (a*b) ≤ F a + F b
  vanish : ∀ k ∈ K, F k = 0
  radial : ∀ x ∈ pSpace c K, F (c.exp x) = ‖h.q x‖

/-- A chain of n small Cartan steps, including its squared energy and
an arbitrary terminal compact factor. -/
def steps (h : TangentMetric c K V) (R : ℝ) : ℕ → Set (G × ℝ)
  | 0 => (fun k : G => (k,(0 : ℝ))) '' (K : Set G)
  | n+1 => (fun p : E × G × ℝ => (c.exp p.1 * p.2.1, ‖h.q p.1‖^2 + p.2.2)) ''
      (pBall h R ×ˢ steps h R n)

theorem stepIff (R : ℝ) (n : ℕ) (g : G) (b : ℝ) :
    (g,b) ∈ steps h R (n+1) ↔ ∃ x ∈ pBall h R, ∃ u a,
      (u,a) ∈ steps h R n ∧ g = c.exp x * u ∧ b = ‖h.q x‖^2 + a := by
  constructor
  · rintro ⟨⟨x,u,a⟩,⟨hx,hu⟩,e⟩
    exact ⟨x,hx,u,a,hu,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
  · rintro ⟨x,hx,u,a,hu,rfl,rfl⟩
    exact ⟨(x,u,a),⟨hx,hu⟩,rfl⟩

theorem stepCons {R : ℝ} {n : ℕ} {x : E} {g : G} {b : ℝ}
    (hx : x ∈ pBall h R) (hg : (g,b) ∈ steps h R n) :
    (c.exp x * g, ‖h.q x‖^2 + b) ∈ steps h R (n+1) :=
  (stepIff R n _ _).mpr ⟨x,hx,g,b,hg,rfl,rfl⟩

theorem straightSteps {R : ℝ} {x : E} {k : G}
    (hx : x ∈ pBall h R) (hk : k ∈ K) (n : ℕ) :
    ((c.exp x)^n * k, (n : ℝ) * ‖h.q x‖^2) ∈ steps h R n := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, Nat.cast_zero, zero_mul]
    exact ⟨k,hk,rfl⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc, Nat.cast_succ, add_mul, one_mul,
      add_comm ((n : ℝ) * ‖h.q x‖^2) (‖h.q x‖^2)]
    exact stepCons hx ih

namespace Gauge
variable (D : Gauge c K h)
include D

theorem rightK (g : G) {k : G} (hk : k ∈ K) : D.F (g*k) = D.F g := by
  have a := D.subadd g k
  have b := D.subadd (g*k) k⁻¹
  rw [D.inv, mul_assoc, mul_inv_cancel, mul_one, D.vanish k hk] at b
  rw [D.vanish k hk] at a
  linarith

theorem leftK (g : G) {k : G} (hk : k ∈ K) : D.F (k*g) = D.F g := by
  rw [← D.inv (k*g), mul_inv_rev, D.rightK _ (K.inv_mem hk), D.inv]

theorem along (x : E) (hx : x ∈ pSpace c K) (s : ℝ) :
    D.F (c.exp (s • x)) = |s| * ‖h.q x‖ := by
  rw [D.radial _ (pScale hx s), map_smul, norm_smul, Real.norm_eq_abs]

theorem powerBound (g : G) (n : ℕ) : D.F (g^n) ≤ (n : ℝ) * D.F g := by
  induction n with
  | zero => rw [pow_zero, D.vanish 1 K.one_mem, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (D.subadd _ _).trans (add_le_add ih le_rfl)

theorem pInjective {x y : E} (hx : x ∈ pSpace c K) (hy : y ∈ pSpace c K)
    (e : h.q x = h.q y) : x = y := by
  have h₁ : x-y ∈ c.realLie K := (h.kernel _).mp (by rw [map_sub, e, sub_self])
  have h₂ : Complex.I • (x-y) ∈ c.realLie K :=
    (h.kernel _).mp ((pIff h _).mp (pSub h hx hy))
  exact sub_eq_zero.mp (D.direct _ h₁ h₂)

theorem sectionMap : ∃ L : V →L[ℝ] E,
    (∀ v, L v ∈ pSpace c K) ∧ (∀ v, h.q (L v) = v) ∧
    ∀ x ∈ pSpace c K, L (h.q x) = x := by
  letI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_surjective h.q.toLinearMap h.onto
  have ex (v : V) : ∃ x ∈ pSpace c K, h.q x = v := by
    obtain ⟨u,rfl⟩ := h.onto v
    obtain ⟨x,hx,_,e,_⟩ := cartan_decomposition c K h D.span D.direct u
    exact ⟨x,hx,e.symm⟩
  choose f hf he using ex
  let L : V →ₗ[ℝ] E := {
    toFun := f
    map_add' := by
      intro a b
      refine D.pInjective (hf _) ?_ ?_
      · rw [pIff h, smul_add, map_add, (pIff h _).mp (hf a),
          (pIff h _).mp (hf b), zero_add]
      · rw [map_add, he, he, he]
    map_smul' := by
      intro t v
      change f (t • v) = t • f v
      refine D.pInjective (hf _) (pScale (hf _) t) ?_
      rw [map_smul, he, he] }
  let A : V →L[ℝ] E := ⟨L,L.continuous_of_finiteDimensional⟩
  exact ⟨A,hf,he,fun x hx => D.pInjective (hf _) hx (he _)⟩

theorem ballCompact (R : ℝ) : IsCompact (pBall h R) := by
  letI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_surjective h.q.toLinearMap h.onto
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨L,hp,hq,hi⟩ := D.sectionMap
  have e : pBall h R = L '' Metric.closedBall 0 R := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      exact ⟨h.q x,by simpa only [Metric.mem_closedBall,dist_zero_right] using hn,hi x hx⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨hp v,?_⟩
      rw [hq]
      simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  rw [e]
  exact (isCompact_closedBall (0 : V) R).image L.continuous

/-- The differential of the local polar multiplication is the identity
in the splitting supplied by the tangent quotient. -/
theorem localPolar (R : ℝ) (hR : 0 < R) :
    ∀ᶠ g in 𝓝 (1 : G), ∃ x ∈ pBall h R, ∃ k ∈ K, g = c.exp x * k := by
  letI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨L,hp,hq,_⟩ := D.sectionMap
  let P := L.comp h.q
  let Q := ContinuousLinearMap.id ℝ E - P
  let A := P.prod Q
  let f : E → E := mulLog c ∘ A
  let v := fun x : E => c.exp (P x) * c.exp (Q x)
  have d : HasStrictFDerivAt (mulLog c) (fderiv ℂ (mulLog c) 0) 0 :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      ((mulLogSmooth c).mono fun _ hu => hu.1.hasFDerivAt)
      (mulLogSmooth c).self_of_nhds.2.continuousAt
  rw [(dMulLog c).fderiv] at d
  let S := (ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E).restrictScalars ℝ
  have dd : HasStrictFDerivAt (mulLog c) S (A 0) := by
    rw [map_zero]
    exact d.restrictScalars ℝ
  let e := ContinuousLinearEquiv.refl ℝ E
  have de : S.comp A = (e : E →L[ℝ] E) := by
    ext x
    change P x + (x - P x) = x
    rw [add_comm, sub_add_cancel]
  have df : HasStrictFDerivAt f (e : E →L[ℝ] E) 0 := by
    rw [← de]
    exact dd.comp (0 : E) A.hasStrictFDerivAt
  have f0 : f 0 = 0 := by
    change c.exp.symm (c.exp (P 0) * c.exp (Q 0)) = 0
    rw [map_zero, map_zero, c.exp_zero, one_mul, logOne c]
  have hm : Filter.map f (𝓝 0) = 𝓝 0 := by
    rw [df.map_nhds_eq_of_equiv, f0]
  have hs : Tendsto (fun x => ‖h.q (P x)‖) (𝓝 (0 : E)) (𝓝 0) := by
    simpa only [Function.comp_apply, map_zero, norm_zero] using
      (h.q.continuous.comp P.continuous).norm.tendsto (0 : E)
  have hv : Continuous v := ((expContinuous c).comp P.continuous).mul
    ((expContinuous c).comp Q.continuous)
  have ht : ∀ᶠ x in 𝓝 (0 : E), v x ∈ c.exp.target :=
    (hv.tendsto 0).eventually (c.exp.open_target.mem_nhds (by
      simpa only [v,map_zero,c.exp_zero,one_mul] using oneTarget c))
  have near : ∀ᶠ y in 𝓝 (0 : E), ∃ x, ‖h.q (P x)‖ < R ∧ v x ∈ c.exp.target ∧ f x = y := by
    rw [← hm]
    change ∀ᶠ x in 𝓝 (0 : E), ∃ u, ‖h.q (P u)‖ < R ∧ v u ∈ c.exp.target ∧ f u = f x
    filter_upwards [hs.eventually (Iio_mem_nhds hR), ht] with x hx hu
    exact ⟨x,hx,hu,rfl⟩
  filter_upwards [c.exp.open_target.mem_nhds (oneTarget c),
    (logNear c).eventually near] with g hg hy
  obtain ⟨x,hx,hu,he⟩ := hy
  have hk : Q x ∈ c.realLie K := by
    apply (h.kernel _).mp
    change h.q (x - L (h.q x)) = 0
    rw [map_sub, hq, sub_self]
  have hk' : c.exp (Q x) ∈ K := by simpa only [one_smul] using hk 1
  refine ⟨P x,⟨hp _,hx.le⟩,c.exp (Q x),hk',?_⟩
  change c.exp.symm (v x) = c.exp.symm g at he
  exact (c.exp.right_inv hg).symm.trans ((congrArg c.exp he.symm).trans (c.exp.right_inv hu))

theorem continuous : Continuous D.F := by
  apply continuous_iff_continuousAt.mpr
  intro g
  change Tendsto D.F (𝓝 g) (𝓝 (D.F g))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have t : Tendsto (fun u : G => u * g⁻¹) (𝓝 g) (𝓝 1) := by
    have a : Continuous (fun u : G => u * g⁻¹) := continuous_id.mul continuous_const
    simpa only [mul_inv_cancel] using a.tendsto g
  filter_upwards [t.eventually (D.localPolar (ε/2) (by linarith))] with u hu
  obtain ⟨x,⟨hx,hn⟩,k,hk,e⟩ := hu
  have small : D.F (u*g⁻¹) ≤ ε/2 := by rw [e,D.rightK _ hk,D.radial _ hx]; exact hn
  have hi := D.subadd (u*g⁻¹) g
  have lo := D.subadd (u*g⁻¹)⁻¹ u
  rw [mul_assoc, inv_mul_cancel, mul_one] at hi
  rw [D.inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at lo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem expBound (x : E) : D.F (c.exp x) ≤ ‖h.q x‖ := by
  obtain ⟨p,hp,hk,he,_⟩ := cartan_decomposition c K h D.span D.direct x
  have ht := (D.continuous.tendsto _).comp (trotter c p (x-p))
  rw [show p + (x-p) = x by rw [add_comm, sub_add_cancel]] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let a := c.exp ((n : ℝ)⁻¹ • p)
  let b := c.exp ((n : ℝ)⁻¹ • (x-p))
  have hb : b ∈ K := hk _
  change D.F ((a*b)^n) ≤ ‖h.q x‖
  refine (D.powerBound _ _).trans ?_
  rw [D.rightK a hb, he]
  change (n : ℝ) * D.F (c.exp ((n : ℝ)⁻¹ • p)) ≤ ‖h.q p‖
  rw [D.along p hp, abs_of_pos (inv_pos.mpr hn'), ← mul_assoc,
    mul_inv_cancel₀ hn'.ne', one_mul]

/-- First-order distance bound in the multiplication chart. -/
theorem tangent (x y : E) (b : ℝ)
    (low : ∀ t : ℝ, 0 < t → t ≤ 1 →
      t*b ≤ D.F (c.exp (t • x) * c.exp (t • y))) : b ≤ ‖h.q (x+y)‖ := by
  have ht := ((h.q.continuous.tendsto _).comp (productLogLimit c x y)).norm
  have hu : Tendsto (fun t : ℝ => c.exp (t • x) * c.exp (t • y)) (𝓝 0) (𝓝 1) := by
    simpa only [one_mul] using (expRayZero c x).mul (expRayZero c y)
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), recipLim.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    (hu.comp recipLim).eventually (c.exp.open_target.mem_nhds (oneTarget c))] with n hn ht' hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let a := c.exp ((n : ℝ)⁻¹ • x) * c.exp ((n : ℝ)⁻¹ • y)
  change a ∈ c.exp.target at hm
  have hf := D.expBound (c.exp.symm a)
  rw [c.exp.right_inv hm] at hf
  have hlow : (n : ℝ)⁻¹*b ≤ D.F a := low _ (inv_pos.mpr hn') (le_of_lt ht')
  change b ≤ ‖h.q ((n : ℝ) • c.exp.symm a)‖
  rw [map_smul, norm_smul, Real.norm_of_nonneg hn'.le]
  calc
    b = (n : ℝ) * ((n : ℝ)⁻¹*b) := by rw [← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow.trans hf) hn'.le

theorem align (x y : E) (hx : x ∈ pSpace c K) (hy : y ∈ pSpace c K)
    (eq : ‖h.q x‖ = ‖h.q y‖)
    (sat : D.F (c.exp x * c.exp y) = ‖h.q x‖ + ‖h.q y‖) : x = y := by
  have lower : ‖h.q x‖ + ‖h.q y‖ ≤ ‖h.q (x+y)‖ := by
    apply D.tangent
    intro t ht ht'
    have ex : c.exp x = c.exp ((1-t) • x) * c.exp (t • x) := by
      rw [← c.exp_add, sub_add_cancel, one_smul]
    have ey : c.exp y = c.exp (t • y) * c.exp ((1-t) • y) := by
      rw [← c.exp_add, show t + (1-t) = 1 by ring, one_smul]
    have b := D.subadd (c.exp ((1-t) • x))
      ((c.exp (t • x) * c.exp (t • y)) * c.exp ((1-t) • y))
    have a := D.subadd (c.exp (t • x) * c.exp (t • y)) (c.exp ((1-t) • y))
    have e : c.exp ((1-t) • x) * ((c.exp (t • x) * c.exp (t • y)) * c.exp ((1-t) • y)) =
        c.exp x * c.exp y := by rw [ex,ey]; simp only [mul_assoc]
    rw [e, sat, D.along _ hx, abs_of_nonneg (sub_nonneg.mpr ht')] at b
    rw [D.along _ hy, abs_of_nonneg (sub_nonneg.mpr ht')] at a
    linarith
  rw [map_add] at lower
  have sq' := pow_le_pow_left₀
    (add_nonneg (norm_nonneg (h.q x)) (norm_nonneg (h.q y))) lower 2
  rw [norm_add_sq_real, eq] at sq'
  have hz : ‖h.q x - h.q y‖^2 ≤ 0 := by
    rw [norm_sub_sq_real, eq]
    linarith only [sq']
  apply D.pInjective hx hy
  by_contra ne
  exact (not_lt_of_ge hz) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))

theorem smallPairs : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ pBall h R, ∀ y ∈ pBall h R,
    ∃ z ∈ pSpace c K, ∃ k ∈ K, c.exp x * c.exp y = c.exp z * k := by
  obtain ⟨L,_,_,hi⟩ := D.sectionMap
  have hc : Continuous (fun p : V × V => c.exp (L p.1) * c.exp (L p.2)) :=
    ((expContinuous c).comp (L.continuous.comp continuous_fst)).mul
      ((expContinuous c).comp (L.continuous.comp continuous_snd))
  have ht : Tendsto (fun p : V × V => c.exp (L p.1) * c.exp (L p.2)) (𝓝 0) (𝓝 1) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, map_zero, c.exp_zero, one_mul] using hc.tendsto 0
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (ht.eventually (D.localPolar 1 (by norm_num)))
  refine ⟨r/2,by linarith,?_⟩
  intro x hx y hy
  have m : (h.q x,h.q y) ∈ Metric.ball (0 : V × V) r := by
    rw [Metric.mem_ball]
    change max (dist (h.q x) 0) (dist (h.q y) 0) < r
    rw [dist_zero_right, dist_zero_right, max_lt_iff]
    constructor <;> linarith [hx.2,hy.2]
  obtain ⟨z,hz,k,hk,e⟩ := hs m
  change c.exp (L (h.q x)) * c.exp (L (h.q y)) = c.exp z * k at e
  rw [hi x hx.1, hi y hy.1] at e
  exact ⟨z,hz.1,k,hk,e⟩

theorem leftSteps {R : ℝ} {k : G} (hk : k ∈ K) {n : ℕ} {g : G} {b : ℝ}
    (hs : (g,b) ∈ steps h R n) : (k*g,b) ∈ steps h R n := by
  induction n generalizing g b with
  | zero =>
    obtain ⟨u,hu,e⟩ := hs
    have e₁ : u = g := congrArg Prod.fst e
    have e₂ : (0 : ℝ) = b := congrArg Prod.snd e
    rw [← e₁, ← e₂]
    exact ⟨k*u,K.mul_mem hk hu,rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,u,a,hu,rfl,rfl⟩ := (stepIff R n g b).mp hs
    have ha : c.Ad k x ∈ pSpace c K := by
      rw [pIff h, ← map_smul (c.Ad k)]
      apply norm_eq_zero.mp
      rw [h.invariant k hk, (pIff h x).mp hx.1, norm_zero]
    have hb : c.Ad k x ∈ pBall h R :=
      ⟨ha,by rw [h.invariant k hk]; exact hx.2⟩
    have hstep := stepCons hb (ih hu)
    rw [h.invariant k hk, expAd c, mul_assoc, mul_assoc, inv_mul_cancel_left] at hstep
    exact hstep

theorem stepsCompact (R : ℝ) (n : ℕ) : IsCompact (steps h R n) := by
  induction n with
  | zero => exact D.compactK.image (continuous_id.prodMk continuous_const)
  | succ n ih =>
    have hc : Continuous (fun p : E × G × ℝ =>
        (c.exp p.1 * p.2.1, ‖h.q p.1‖^2 + p.2.2)) :=
      (((expContinuous c).comp continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk
        (((h.q.continuous.comp continuous_fst).norm.pow 2).add
          (continuous_snd.comp continuous_snd))
    exact ((D.ballCompact R).prod ih).image hc

theorem cover (R : ℝ) (hR : 0 < R) (g : G) : ∃ n b, (g,b) ∈ steps h R n := by
  refine generate (fun a : G => ∃ n b, (a,b) ∈ steps h R n)
    ⟨0,0,1,K.one_mem,rfl⟩ ?_ g
  filter_upwards [D.localPolar R hR] with a ha
  intro b hb
  obtain ⟨n,t,ht⟩ := hb
  obtain ⟨x,hx,k,hk,rfl⟩ := ha
  rw [mul_assoc]
  exact ⟨n+1,_,stepCons hx (D.leftSteps hk ht)⟩

/-- Replacing adjacent steps by two halves of their short polar chord
forces equal speeds and equality in the triangle inequality. -/
theorem minStraight {R : ℝ} (hR : 0 < R)
    (pairs : ∀ x ∈ pBall h R, ∀ y ∈ pBall h R,
      ∃ z ∈ pSpace c K, ∃ k ∈ K, c.exp x * c.exp y = c.exp z * k)
    {n : ℕ} {g : G} {b : ℝ} (hs : (g,b) ∈ steps h R n)
    (hm : ∀ a, (g,a) ∈ steps h R n → b ≤ a) :
    ∃ x ∈ pBall h R, ∃ k ∈ K, g = c.exp x ^ n * k ∧ b = (n : ℝ) * ‖h.q x‖^2 := by
  induction n generalizing g b with
  | zero =>
    obtain ⟨k,hk,e⟩ := hs
    have e₁ : k = g := congrArg Prod.fst e
    have e₂ : (0 : ℝ) = b := congrArg Prod.snd e
    refine ⟨0,⟨pZero h,by simpa using hR.le⟩,k,hk,?_,?_⟩
    · simpa only [pow_zero,one_mul] using e₁.symm
    · simpa only [Nat.cast_zero,zero_mul] using e₂.symm
  | succ n ih =>
    obtain ⟨x,hx,u,a,hu,rfl,rfl⟩ := (stepIff R n g b).mp hs
    have m : ∀ s, (u,s) ∈ steps h R n → a ≤ s := by
      intro s hstep
      have := hm _ (stepCons hx hstep)
      linarith
    obtain ⟨y,hy,k,hk,rfl,rfl⟩ := ih hu m
    cases n with
    | zero =>
      exact ⟨x,hx,k,hk,by simp,by simp⟩
    | succ n =>
      obtain ⟨z,hz,l,hl,e⟩ := pairs x hx y hy
      have fe : D.F (c.exp x * c.exp y) = ‖h.q z‖ := by
        rw [e, D.rightK _ hl, D.radial _ hz]
      have bound := D.subadd (c.exp x) (c.exp y)
      rw [fe, D.radial _ hx.1, D.radial _ hy.1] at bound
      let w := (1/2 : ℝ) • z
      have hw : ‖h.q w‖ = (1/2 : ℝ) * ‖h.q z‖ := by
        rw [show w = (1/2 : ℝ) • z from rfl, map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      have hw' : w ∈ pBall h R :=
        ⟨pScale hz _,by rw [hw]; linarith [hx.2,hy.2]⟩
      have ew : c.exp z = c.exp w * c.exp w := by
        change c.exp z = c.exp ((1/2 : ℝ) • z) * c.exp ((1/2 : ℝ) • z)
        rw [← c.exp_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
      have alt := stepCons hw' (stepCons hw' (D.leftSteps hl (straightSteps hy hk n)))
      have eg : c.exp x * (c.exp y ^ (n+1) * k) =
          c.exp w * (c.exp w * (l * (c.exp y ^ n * k))) := by
        rw [pow_succ', mul_assoc (c.exp y), ← mul_assoc (c.exp x), e, ew]
        simp only [mul_assoc]
      rw [← eg] at alt
      have min := hm _ alt
      rw [Nat.cast_succ, hw] at min
      have sqle := pow_le_pow_left₀ (norm_nonneg _) bound 2
      have eq : ‖h.q x‖ = ‖h.q y‖ := by
        nlinarith only [min,sqle,sq_nonneg (‖h.q x‖ - ‖h.q y‖)]
      have sat : ‖h.q z‖ = ‖h.q x‖ + ‖h.q y‖ := by
        by_contra ne
        have lt := mul_self_lt_mul_self (norm_nonneg _) (lt_of_le_of_ne bound ne)
        nlinarith only [min,lt,sq_nonneg (‖h.q x‖ - ‖h.q y‖)]
      have xy := D.align x y hx.1 hy.1 eq (fe.trans sat)
      subst y
      refine ⟨x,hx,k,hk,?_,?_⟩
      · rw [pow_succ' _ (n+1), mul_assoc]
      · simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
        ring

theorem polar (g : G) : ∃ x ∈ pSpace c K, ∃ k ∈ K, g = c.exp x * k := by
  obtain ⟨R,hR,pairs⟩ := D.smallPairs
  obtain ⟨n,b,hs⟩ := D.cover R hR g
  let S := steps h R n ∩ {p : G × ℝ | p.1 = g}
  have hc : IsCompact S := (D.stepsCompact R n).inter_right
    (isClosed_eq continuous_fst continuous_const)
  obtain ⟨⟨u,a⟩,⟨hu,he⟩,hm⟩ := hc.exists_isMinOn ⟨(g,b),hs,rfl⟩
    (continuous_snd.continuousOn : ContinuousOn (fun p : G × ℝ => p.2) S)
  change u = g at he
  subst u
  have min : ∀ t, (g,t) ∈ steps h R n → a ≤ t :=
    fun t ht => hm (show (g,t) ∈ S from ⟨ht,rfl⟩)
  obtain ⟨x,hx,k,hk,e,_⟩ := D.minStraight hR pairs hu min
  exact ⟨(n : ℝ) • x,pScale hx.1 _,k,hk,by rw [expNat c]; exact e⟩

theorem compactSublevel (R : ℝ) : IsCompact {g : G | D.F g ≤ R} := by
  have e : {g : G | D.F g ≤ R} =
      (fun p : E × G => c.exp p.1 * p.2) '' (pBall h R ×ˢ (K : Set G)) := by
    ext g
    constructor
    · intro hg
      obtain ⟨x,hx,k,hk,rfl⟩ := D.polar g
      change D.F (c.exp x * k) ≤ R at hg
      rw [D.rightK _ hk, D.radial _ hx] at hg
      exact ⟨(x,k),⟨⟨hx,hg⟩,hk⟩,rfl⟩
    · rintro ⟨⟨x,k⟩,⟨hx,hk⟩,rfl⟩
      change D.F (c.exp x * k) ≤ R
      rw [D.rightK _ hk, D.radial _ hx.1]
      exact hx.2
  rw [e]
  exact ((D.ballCompact R).prod D.compactK).image
    (((expContinuous c).comp continuous_fst).mul continuous_snd)

end Gauge
end ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
end