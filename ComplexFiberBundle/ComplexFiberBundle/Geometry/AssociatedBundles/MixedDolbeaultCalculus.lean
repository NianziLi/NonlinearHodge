import ComplexFiberBundle.Geometry.AssociatedBundles.DirectImageHolomorphicity

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.ComplexGeometry.AssociatedBundle (HolomorphicAction coeff01)
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td td_comp td_pair)
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Theorem237
universe u
variable {R S G Y : ComplexManifold.{u}}
variable [Group G.carrier]
variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {P : PrincipalGeometry R S G} {A : Coefficients G V} {B : Coefficients G W}

section Regularity

variable {E F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem hol_smooth {f : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : ContDiffAt ℝ ∞ f x := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp
    (show {y | DifferentiableAt ℂ f y} ∈ 𝓝 x from h)
  have hm : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f z := by
    intro z hz
    exact (show DifferentiableAt ℂ f z from hU hz).mdifferentiableAt
  exact contMDiffAt_iff_contDiffAt.mp
    (Submersion.smoothAt_of_holomorphicCoordinate hu hm x hx)

theorem scalar_hol_smooth {f : E → ℂ} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : ContDiffAt ℝ ∞ f x := by
  have j : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (fun z => (z,f z)) y := by
    filter_upwards [h] with y hy
    exact differentiableAt_id.prodMk hy
  exact (ContinuousLinearMap.snd ℝ E ℂ).contDiff.contDiffAt.comp x (hol_smooth j)

end Regularity

variable [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

section JointSmoothness

variable [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

def JointSmooth (S Y : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [NormedSpace ℝ Y.model]
    (a : S.model → Y.carrier → Y.model) (x : S.model) : Prop :=
  ∀ (q : Y.model → Y.carrier) (t : Y.model), Plot Y q t →
    ∀ f : Y.carrier → Y.model,
      (∀ᶠ y in 𝓝 (q t), MDifferentiableAt (modelI Y) 𝓘(ℂ,Y.model) f y) →
      ContDiffAt ℝ ∞ (fun z : S.model × Y.model =>
        td (modelI Y) 𝓘(ℂ,Y.model) f (q z.2) (a z.1 (q z.2))) (x,t)

/-- Smoothness of the family on the product is equivalent to smoothness
    of its finite-dimensional holomorphic-field coefficients. -/
theorem jointSmooth_iff (d : FiniteDimensional ℂ (HField Y))
    (a : S.model → HField Y) (x : S.model) :
    JointSmooth S Y (fun z => (a z).val) x ↔
      ∀ L : HField Y →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun z => L (a z)) x := by
  letI : FiniteDimensional ℂ (HField Y) := d
  constructor
  · intro h L
    let H : Submodule ℂ (Module.Dual ℂ (HField Y)) := {
      carrier := {l | ContDiffAt ℝ ∞ (fun z => l (a z)) x}
      zero_mem' := by
        change ContDiffAt ℝ ∞ (fun _ : S.model => (0 : ℂ)) x
        apply contDiffAt_const
      add_mem' := by
        intro l m hl hm
        change ContDiffAt ℝ ∞ (fun z => l (a z)) x at hl
        change ContDiffAt ℝ ∞ (fun z => m (a z)) x at hm
        exact hl.add hm
      smul_mem' := by
        intro c l hl
        change ContDiffAt ℝ ∞ (fun z => l (a z)) x at hl
        have hc : ContDiffAt ℝ ∞ (fun _ : S.model => c) x := by
          apply contDiffAt_const
        exact hc.smul hl }
    refine all_tests d H ?_ L
    intro y l
    have hp : Plot Y (fun _ => y) (0 : Y.model) :=
      Eventually.of_forall fun _ => mdifferentiableAt_const
    have e := h (fun _ => y) 0 hp (encode Y y) (encode_near Y y)
    have c : ContDiffAt ℝ ∞ (fun _ : S.model => (0 : Y.model)) x := by
      apply contDiffAt_const
    have j : ContDiffAt ℝ ∞ (fun z : S.model => (z,(0 : Y.model))) x :=
      contDiffAt_id.prodMk c
    exact (l.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp x
      (e.comp x j)
  · intro h q t hq f hf
    classical
    let b := Module.finBasis ℂ (HField Y)
    let term (i : Fin (Module.finrank ℂ (HField Y))) (z : S.model × Y.model) :=
      b.coord i (a z.1) • observe Y f (q z.2) (b i)
    have hs (I : Finset (Fin (Module.finrank ℂ (HField Y)))) :
        ContDiffAt ℝ ∞ (fun z => ∑ i ∈ I, term i z) (x,t) := by
      induction I using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        apply contDiffAt_const
      | @insert i I hi ih =>
        let scalar : S.model → ℂ := fun z => b.coord i (a z)
        have ds : ContDiffAt ℝ ∞ scalar x := h (b.coord i)
        have dfst : ContDiffAt ℝ ∞ (fun z : S.model × Y.model => z.1) (x,t) :=
          (ContinuousLinearMap.fst ℝ S.model Y.model).contDiff.contDiffAt
        have u := ds.comp (x,t) dfst
        have hv : ∀ᶠ y in 𝓝 t, DifferentiableAt ℂ
            (fun z => observe Y f (q z) (b i)) y := by
          filter_upwards [near_near hq,
            hq.self_of_nhds.continuousAt.tendsto.eventually (near_near hf)] with y hy hfy
          exact (b i).property q y hy f hfy
        let field : Y.model → Y.model := fun z => observe Y f (q z) (b i)
        have dy : ContDiffAt ℝ ∞ field t := hol_smooth hv
        have dsnd : ContDiffAt ℝ ∞ (fun z : S.model × Y.model => z.2) (x,t) :=
          (ContinuousLinearMap.snd ℝ S.model Y.model).contDiff.contDiffAt
        have v := dy.comp (x,t) dsnd
        simp only [Finset.sum_insert hi]
        exact (u.smul v).add ih
    have e : (fun z : S.model × Y.model => ∑ i, term i z) =
        (fun z : S.model × Y.model => observe Y f (q z.2) (a z.1)) := by
      funext z
      exact (expand_observation f (q z.2) (a z.1)).symm
    have d' := hs Finset.univ
    rw [e] at d'
    exact d'

end JointSmoothness

def Regular (P : PrincipalGeometry R S G) (a : Raw S V) (s : S.carrier) : Prop :=
  ∀ k, s ∈ (baseCover P).U k → ∀ (p : S.model → S.carrier) (x : S.model),
    p x = s → Plot S p x → ∀ v L, ContDiffAt ℝ ∞ (sample a k p v L) x

def Smooth (P : PrincipalGeometry R S G) (A : Coefficients G V) (a : Raw S V)
    (s : S.carrier) : Prop := TensorAt P A a s ∧ Regular P a s

theorem regular_hol {a : Raw S V} {s : S.carrier}
    (h : ∀ᶠ t in 𝓝 s, RawHol P a t) : Regular P a s := by
  intro k hk p x e hp v L
  apply scalar_hol_smooth
  have ht : ∀ᶠ t in 𝓝 (p x), RawHol P a t ∧ t ∈ (baseCover P).U k := by
    rw [e]
    exact h.and (show ∀ᶠ t in 𝓝 s, t ∈ (baseCover P).U k from
      ((baseCover P).op k).mem_nhds hk)
  filter_upwards [hp.self_of_nhds.continuousAt.tendsto.eventually ht,near_near hp]
    with z hz hpz
  exact hz.1 k hz.2 p z rfl hpz v L

omit [IsScalarTower ℝ ℂ S.model] in
theorem regular_sub {a b : Raw S V} {s : S.carrier}
    (ha : Regular P a s) (hb : Regular P b s) : Regular P (a - b) s := by
  intro k hk p x e hp v L
  rw [sample_sub]
  exact (ha k hk p x e hp v L).sub (hb k hk p x e hp v L)

omit [IsScalarTower ℝ ℂ S.model] in
theorem regular_post (T : V →ₗ[ℂ] W) {a : Raw S V} {s : S.carrier}
    (ha : Regular P a s) : Regular P (post T a) s := by
  intro k hk p x e hp v L
  exact ha k hk p x e hp v (L.comp T)

omit [IsScalarTower ℝ ℂ S.model] in
theorem smooth_sub {a b : Raw S V} {s : S.carrier}
    (ha : Smooth P A a s) (hb : Smooth P A b s) : Smooth P A (a - b) s := by
  refine ⟨?_,regular_sub ha.2 hb.2⟩
  intro k l hk hl v
  change a l s v - b l s v = A.move (transG P k l s) (a k s v - b k s v)
  rw [ha.1 k l hk hl v,hb.1 k l hk hl v,map_sub]

omit [IsScalarTower ℝ ℂ S.model] in
theorem smooth_post {T : V →ₗ[ℂ] W} (h : Intertwines A B T)
    {a : Raw S V} {s : S.carrier} (ha : Smooth P A a s) :
    Smooth P B (post T a) s :=
  ⟨tensor_post h ha.1,regular_post T ha.2⟩

/- The exterior-product sign is included when ∂̄ is evaluated on (v,w̄). -/

def antiPart (a b : ℂ) : ℂ := -(2 : ℂ)⁻¹ * (a + Complex.I * b)

theorem antiPart_wirtinger (a b : ℂ) : antiPart a b = -coeff01 a b := by
  change -(2 : ℂ)⁻¹ * (a + Complex.I * b) = -((2 : ℂ)⁻¹ * (a + Complex.I * b))
  rw [neg_mul]

theorem antiPart_formula (a b : ℂ) :
    antiPart a b = -((a + Complex.I * b) / 2) := by
  unfold antiPart
  rw [neg_mul,div_eq_mul_inv,mul_comm]

section ScalarDifferential

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E]

def mixedDeriv (f : E → ℂ) (x w : E) : ℂ :=
  antiPart (fderiv ℝ f x w) (fderiv ℝ f x (Complex.I • w))

def barLinear (w : E) : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (-(2 : ℂ)⁻¹) • (ContinuousLinearMap.apply ℝ ℂ w +
    Complex.I • ContinuousLinearMap.apply ℝ ℂ (Complex.I • w))

theorem mixedDeriv_germ {f g : E → ℂ} {x : E}
    (h : f =ᶠ[𝓝 x] g) (w : E) : mixedDeriv f x w = mixedDeriv g x w := by
  have e : fderiv ℝ f x = fderiv ℝ g x := by
    apply Filter.EventuallyEq.fderiv_eq
    exact h
  unfold mixedDeriv
  rw [e]

theorem mixedDeriv_sub {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : E) :
    mixedDeriv (f - g) x w = mixedDeriv f x w - mixedDeriv g x w := by
  have e : fderiv ℝ (f - g) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change barLinear w (fderiv ℝ (f - g) x) =
    barLinear w (fderiv ℝ f x) - barLinear w (fderiv ℝ g x)
  rw [e,map_sub]

theorem mixedDeriv_neg {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (w : E) :
    mixedDeriv (-f) x w = -mixedDeriv f x w := by
  have e : fderiv ℝ (-f) x = -fderiv ℝ f x := hf.hasFDerivAt.neg.fderiv
  change barLinear w (fderiv ℝ (-f) x) = -barLinear w (fderiv ℝ f x)
  rw [e,map_neg]

theorem mixedDeriv_hol [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x : E}
    (h : DifferentiableAt ℂ f x) (w : E) : mixedDeriv f x w = 0 := by
  have e := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  unfold mixedDeriv
  rw [e]
  change antiPart (fderiv ℂ f x w) (fderiv ℂ f x (Complex.I • w)) = 0
  rw [map_smul]
  change -(2 : ℂ)⁻¹ * (fderiv ℂ f x w +
    Complex.I * (Complex.I * fderiv ℂ f x w)) = 0
  rw [← mul_assoc Complex.I Complex.I,Complex.I_mul_I,neg_one_mul,add_neg_cancel,mul_zero]

/-- The kernel is the Cauchy–Riemann condition from the project's
    local Dolbeault calculus. -/
theorem hol_of_mixedDeriv_zero [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x : E}
    (h : DifferentiableAt ℝ f x) (hz : ∀ w, mixedDeriv f x w = 0) :
    DifferentiableAt ℂ f x := by
  apply LocalDolbeault.differentiableAt_of_dbar_eq_zero h
  apply ContinuousLinearMap.ext
  intro w
  change (2 : ℂ)⁻¹ • (fderiv ℝ f x w +
    Complex.I • fderiv ℝ f x (Complex.I • w)) = 0
  have e := hz w
  unfold mixedDeriv at e
  rw [antiPart_wirtinger,neg_eq_zero] at e
  exact e

theorem mixedDeriv_smooth {f : E → ℂ} {x : E} (h : ContDiffAt ℝ ∞ f x) (w : E) :
    ContDiffAt ℝ ∞ (fun z => mixedDeriv f z w) x := by
  have dh : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  exact (barLinear w).contDiff.contDiffAt.comp x dh

/-- The alternating second antiholomorphic derivative vanishes by
    symmetry of the real second derivative. -/
theorem mixedDeriv_comm {f : E → ℂ} {x : E} (h : ContDiffAt ℝ ∞ f x) (w r : E) :
    mixedDeriv (fun z => mixedDeriv f z w) x r =
      mixedDeriv (fun z => mixedDeriv f z r) x w := by
  have dh : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ f) x := dh.differentiableAt (by simp)
  have hd (u : E) : fderiv ℝ (fun z => mixedDeriv f z u) x =
      (barLinear u).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((barLinear u).hasFDerivAt.comp x d₂.hasFDerivAt).fderiv
  let H := fderiv ℝ (fderiv ℝ f) x
  have sym (a b : E) : H a b = H b a := h.isSymmSndFDerivAt (by simp) a b
  change antiPart (fderiv ℝ (fun z => mixedDeriv f z w) x r)
      (fderiv ℝ (fun z => mixedDeriv f z w) x (Complex.I • r)) =
    antiPart (fderiv ℝ (fun z => mixedDeriv f z r) x w)
      (fderiv ℝ (fun z => mixedDeriv f z r) x (Complex.I • w))
  rw [hd w,hd r]
  change antiPart (antiPart (H r w) (H r (Complex.I • w)))
      (antiPart (H (Complex.I • r) w) (H (Complex.I • r) (Complex.I • w))) =
    antiPart (antiPart (H w r) (H w (Complex.I • r)))
      (antiPart (H (Complex.I • w) r) (H (Complex.I • w) (Complex.I • r)))
  rw [sym r w,sym r (Complex.I • w),sym (Complex.I • r) w,
    sym (Complex.I • r) (Complex.I • w)]
  unfold antiPart
  ring

end ScalarDifferential

/-- Mixed forms are evaluated on a holomorphic plot, two tangent
    directions, and a linear functional on the coefficient space. -/
abbrev MixedTable (S : ComplexManifold.{u}) (V : Type u)
    [AddCommGroup V] [Module ℂ V] :=
  S.carrier → (S.model → S.carrier) → S.model → S.model → S.model →
    (V →ₗ[ℂ] ℂ) → ℂ

def dbar (a : Raw S V) : MixedTable S V :=
  fun k p x v w L => mixedDeriv (sample a k p v L) x w

def Equal11 (P : PrincipalGeometry R S G) (s : S.carrier)
    (a b : MixedTable S V) : Prop :=
  ∀ k, s ∈ (baseCover P).U k → ∀ (p : S.model → S.carrier) (x : S.model),
    p x = s → Plot S p x → ∀ v w L, a k p x v w L = b k p x v w L

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem equal11_refl (P : PrincipalGeometry R S G) (s : S.carrier)
    (a : MixedTable S V) : Equal11 P s a a := by
  intro k hk p x e hp v w L
  rfl

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem equal11_trans {s : S.carrier} {a b c : MixedTable S V}
    (h : Equal11 P s a b) (q : Equal11 P s b c) : Equal11 P s a c := by
  intro k hk p x e hp v w L
  exact (h k hk p x e hp v w L).trans (q k hk p x e hp v w L)

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem equal11_sub {s : S.carrier} {a b c d : MixedTable S V}
    (h : Equal11 P s a b) (q : Equal11 P s c d) : Equal11 P s (a - c) (b - d) := by
  intro k hk p x e hp v w L
  exact congrArg₂ (fun u t : ℂ => u - t) (h k hk p x e hp v w L) (q k hk p x e hp v w L)

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem equal11_neg {s : S.carrier} {a b : MixedTable S V}
    (h : Equal11 P s a b) : Equal11 P s (-a) (-b) := by
  intro k hk p x e hp v w L
  exact congrArg Neg.neg (h k hk p x e hp v w L)

theorem dbar_hol {a : Raw S V} {s : S.carrier} (ha : RawHol P a s) :
    Equal11 P s (dbar a) 0 := by
  intro k hk p x e hp v w L
  exact mixedDeriv_hol (ha k hk p x e hp v L) w

omit [IsScalarTower ℝ ℂ S.model] in
theorem dbar_sub {a b : Raw S V} {s : S.carrier}
    (ha : Regular P a s) (hb : Regular P b s) :
    Equal11 P s (dbar (a - b)) (dbar a - dbar b) := by
  intro k hk p x e hp v w L
  change mixedDeriv (sample (a - b) k p v L) x w =
    mixedDeriv (sample a k p v L) x w - mixedDeriv (sample b k p v L) x w
  rw [sample_sub]
  exact mixedDeriv_sub ((ha k hk p x e hp v L).differentiableAt (by simp))
    ((hb k hk p x e hp v L).differentiableAt (by simp)) w

omit [IsScalarTower ℝ ℂ S.model] in
theorem dbar_neg {a : Raw S V} {s : S.carrier} (ha : Regular P a s) :
    Equal11 P s (dbar (-a)) (-dbar a) := by
  intro k hk p x e hp v w L
  have en : sample (-a) k p v L = -sample a k p v L := by
    funext z
    exact map_neg L (pulled a k p v z)
  change mixedDeriv (sample (-a) k p v L) x w = -mixedDeriv (sample a k p v L) x w
  rw [en]
  exact mixedDeriv_neg ((ha k hk p x e hp v L).differentiableAt (by simp)) w

def Hol (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (a : Raw S V) (s : S.carrier) : Prop :=
  Smooth P A a s ∧ Equal11 P s (dbar a) 0

theorem hol_iff (a : Raw S V) (s : S.carrier) :
    Hol P A a s ↔ Smooth P A a s ∧ RawHol P a s := by
  constructor
  · rintro ⟨hs,hz⟩
    refine ⟨hs,?_⟩
    intro k hk p x e hp v L
    apply hol_of_mixedDeriv_zero ((hs.2 k hk p x e hp v L).differentiableAt (by simp))
    intro w
    exact hz k hk p x e hp v w L
  · rintro ⟨hs,hh⟩
    exact ⟨hs,dbar_hol hh⟩

theorem hol_zero (P : PrincipalGeometry R S G) (A : Coefficients G V) (s : S.carrier) :
    Hol P A 0 s := by
  have hz (t : S.carrier) : RawHol P (0 : Raw S V) t := by
    intro k hk p x e hp v L
    change DifferentiableAt ℂ (fun _ : S.model => L 0) x
    apply differentiableAt_const
  refine ⟨⟨?_,regular_hol (Eventually.of_forall hz)⟩,dbar_hol (hz s)⟩
  intro k l hk hl v
  exact (map_zero (A.move (transG P k l s))).symm

theorem smooth_neg {a : Raw S V} {s : S.carrier} (ha : Smooth P A a s) :
    Smooth P A (-a) s := by
  simpa only [zero_sub] using smooth_sub (hol_zero P A s).1 ha

theorem hol_sub {a b : Raw S V} {s : S.carrier}
    (ha : Hol P A a s) (hb : Hol P A b s) : Hol P A (a - b) s := by
  refine ⟨smooth_sub ha.1 hb.1,?_⟩
  have q := equal11_trans (dbar_sub ha.1.2 hb.1.2) (equal11_sub ha.2 hb.2)
  rw [sub_zero] at q
  exact q

theorem hol_neg {a : Raw S V} {s : S.carrier} (ha : Hol P A a s) :
    Hol P A (-a) s := by
  simpa only [zero_sub] using hol_sub (hol_zero P A s) ha

theorem hol_post {T : V →ₗ[ℂ] W} (h : Intertwines A B T)
    {a : Raw S V} {s : S.carrier} (ha : Hol P A a s) : Hol P B (post T a) s := by
  refine ⟨smooth_post h ha.1,?_⟩
  intro k hk p x e hp v w L
  exact ha.2 k hk p x e hp v w (L.comp T)

theorem splitting_difference_hol (P : PrincipalGeometry R S G) (i j s : S.carrier)
    (hi : s ∈ (baseCover P).U i) (hj : s ∈ (baseCover P).U j) :
    Hol P (adCoeff P) (flatLift P j - flatLift P i) s := by
  have hn : ∀ᶠ t in 𝓝 s, RawHol P (flatLift P j - flatLift P i) t := by
    filter_upwards [((baseCover P).op i).mem_nhds hi,((baseCover P).op j).mem_nhds hj]
      with t ht hu
    exact rawHol_sub (flat_hol P j t hu) (flat_hol P i t ht)
  refine ⟨⟨?_,regular_hol hn⟩,dbar_hol hn.self_of_nhds⟩
  intro k l hk hl v
  change flatLift P j l s v - flatLift P i l s v =
    (adCoeff P).move (transG P k l s) (flatLift P j k s v - flatLift P i k s v)
  rw [flat_change P j k l s hj hk hl v,flat_change P i k l s hi hk hl v,map_sub]
  abel

end NzLean.ComplexGeometry.Theorem237
end
