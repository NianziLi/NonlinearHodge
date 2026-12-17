import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
Real local coordinates for the change of a vertical covariant two-tensor.
Only germs are used. In source coordinates write p = (s,y). In target
coordinates G is the inverse trivialisation and π is its first component.
The tensor may be represented by any smooth ambient extension (e.g. extend
by zero on the chosen horizontal complement). Verticality of the brackets
makes its value on off-vertical arguments immaterial.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.MovingVertical

open VectorField Filter Topology

variable {B V X : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Cov (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X → X →L[ℝ] X →L[ℝ] ℝ

def lie (T : Cov X) (h A C : X → X) (x : X) : ℝ :=
  fderiv ℝ (fun z => T z (A z) (C z)) x (h x) -
    T x (lieBracket ℝ h A x) (C x) - T x (A x) (lieBracket ℝ h C x)

/-- In particular this shows that the expression depends only on A x and C x. -/
theorem tensorial {T : Cov X} {h A C : X → X} {x : X}
    (hT : DifferentiableAt ℝ T x) (hA : DifferentiableAt ℝ A x)
    (hC : DifferentiableAt ℝ C x) :
    lie T h A C x = fderiv ℝ T x (h x) (A x) (C x) +
      T x (fderiv ℝ h x (A x)) (C x) + T x (A x) (fderiv ℝ h x (C x)) := by
  have hd := (hT.hasFDerivAt.clm_apply hA.hasFDerivAt).clm_apply hC.hasFDerivAt
  unfold lie lieBracket
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, sub_apply, map_sub]
  ring

def proj (G : X → B × V) (x : X) : B := (G x).1

def lift (G : X → B × V) (H : X → B →L[ℝ] X) (ξ : B → B) (x : X) : X :=
  H x (ξ (proj G x))

def Z (F : B × V → X) (G : X → B × V) (H : X → B →L[ℝ] X)
    (s u : B) (y : V) : V :=
  (fderiv ℝ G (F (s,y)) (H (F (s,y)) u)).2

def vert (F : B × V → X) (p : B × V) (v : V) : X :=
  fderiv ℝ F p (0,v)

def pull (F : B × V → X) (T : Cov X) (p : B × V) (v w : V) : ℝ :=
  T (F p) (vert F p v) (vert F p w)

def fibreLie (R : V → V → V → ℝ) (W : V → V) (y v w : V) : ℝ :=
  fderiv ℝ (fun z => R z v w) y (W y) -
    R y (lieBracket ℝ W (fun _ => v) y) w - R y v (lieBracket ℝ W (fun _ => w) y)

variable {F : B × V → X} {G : X → B × V} {H : X → B →L[ℝ] X}
  {p : B × V} {T : Cov X} {ξ : B → B}

structure ChartAt (F : B × V → X) (G : X → B × V) (H : X → B →L[ℝ] X)
    (p : B × V) : Prop where
  smoothF : ContDiffAt ℝ 2 F p
  smoothG : ContDiffAt ℝ 2 G (F p)
  smoothH : DifferentiableAt ℝ H (F p)
  gf : ∀ᶠ q in 𝓝 p, G (F q) = q
  fg : ∀ᶠ x in 𝓝 (F p), F (G x) = x
  split : ∀ᶠ x in 𝓝 (F p), ∀ u, fderiv ℝ (proj G) x (H x u) = u

theorem ChartAt.nearby (a : ChartAt F G H p) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 F q ∧ ContDiffAt ℝ 2 G (F q) ∧ G (F q) = q ∧
    (∀ᶠ x in 𝓝 (F q), F (G x) = x) ∧ (∀ u, fderiv ℝ (proj G) (F q) (H (F q) u) = u) := by
  have hf := a.smoothF.continuousAt.tendsto
  filter_upwards [a.smoothF.eventually (by simp), hf.eventually (a.smoothG.eventually (by simp)),
    a.gf, hf.eventually (eventually_eventually_nhds.mpr a.fg), hf.eventually a.split]
    with q h1 h2 h3 h4 h5 using ⟨h1,h2,h3,h4,h5⟩

theorem ChartAt.forward (a : ChartAt F G H p) :
    ∀ᶠ q in 𝓝 p, ∀ u, fderiv ℝ F q (u, Z F G H q.1 u q.2) = H (F q) u := by
  filter_upwards [a.nearby] with q hq
  obtain ⟨hf,hg,he,hfg,hs⟩ := hq
  have hgd := hg.differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ F (G (F q)) := by rw [he]; exact hf.differentiableAt (by simp)
  have hd := (hfd.hasFDerivAt.comp (F q) hgd.hasFDerivAt).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 (F q)] F ∘ G from hfg.mono fun _ h => h.symm)
  have hi := hd.fderiv
  rw [he] at hi
  intro u
  have hu := hs u
  unfold proj at hu
  rw [hgd.hasFDerivAt.fst.fderiv] at hu
  have hu' : (fderiv ℝ G (F q) (H (F q) u)).1 = u := hu
  have h := congrArg (fun L : X →L[ℝ] X => L (H (F q) u)) hi.symm
  simp only [ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply] at h
  have heq : (u, Z F G H q.1 u q.2) = fderiv ℝ G (F q) (H (F q) u) :=
    Prod.ext hu'.symm rfl
  rw [heq]
  exact h

theorem ChartAt.dlift (a : ChartAt F G H p) (hξ : DifferentiableAt ℝ ξ p.1) :
    DifferentiableAt ℝ (lift G H ξ) (F p) := by
  have h : DifferentiableAt ℝ ξ (proj G (F p)) := by
    unfold proj
    rw [a.gf.self_of_nhds]
    exact hξ
  exact a.smoothH.clm_apply (h.comp (F p) (a.smoothG.fst.differentiableAt (by simp)))

theorem ChartAt.dZ (a : ChartAt F G H p) (u : B) :
    DifferentiableAt ℝ (Z F G H p.1 u) p.2 := by
  have g := (a.smoothG.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have z := (g.clm_apply (a.smoothH.clm_apply (differentiableAt_const u))).snd
  have f := a.smoothF.differentiableAt (by simp)
  have hz := (z.comp p f).comp (f := (fun y => (p.1,y))) p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
  exact hz

/-- The bracket with a projectable lift is again vertical. -/
theorem ChartAt.bracket (a : ChartAt F G H p) (hξ : DifferentiableAt ℝ ξ p.1)
    {A : X → X} (hA : DifferentiableAt ℝ A (F p))
    (hv : ∀ᶠ x in 𝓝 (F p), fderiv ℝ (proj G) x (A x) = 0) :
    fderiv ℝ (proj G) (F p) (lieBracket ℝ (lift G H ξ) A (F p)) = 0 := by
  have h : ContDiffAt ℝ 2 (proj G) (F p) := a.smoothG.fst
  have he : DifferentiableAt ℝ ξ (proj G (F p)) := by
    unfold proj
    rw [a.gf.self_of_nhds]
    exact hξ
  have e1 : (fun x => fderiv ℝ (proj G) x (A x)) =ᶠ[𝓝 (F p)] (fun _ => (0 : B)) := hv
  have e2 : (fun x => fderiv ℝ (proj G) x (lift G H ξ x)) =ᶠ[𝓝 (F p)] ξ ∘ proj G :=
    a.split.mono fun _ hi => hi _
  rw [fderiv_apply_lieBracket h (by simp) (a.dlift hξ) hA, e1.fderiv_eq, e2.fderiv_eq,
    (he.hasFDerivAt.comp (F p) (h.differentiableAt (by simp)).hasFDerivAt).fderiv]
  simp [hv.self_of_nhds]

/-- Differentiate the lifting equation only in the fibre. Thus no derivative of
the chosen base extension remains. The second derivative of the chart is
needed on both sides and cancels by symmetry. -/
theorem ChartAt.lift_derivative (a : ChartAt F G H p) (hξ : DifferentiableAt ℝ ξ p.1)
    (v : V) :
    fderiv ℝ (lift G H ξ) (F p) (vert F p v) =
      vert F p (fderiv ℝ (Z F G H p.1 (ξ p.1)) p.2 v) +
      fderiv ℝ (fderiv ℝ F) p (ξ p.1,Z F G H p.1 (ξ p.1) p.2) (0,v) := by
  have e := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
  have hf := a.smoothF.differentiableAt (by simp)
  have hd := (a.smoothF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hw := (hasFDerivAt_const (𝕜 := ℝ) (ξ p.1) p.2).prodMk (a.dZ (ξ p.1)).hasFDerivAt
  have hr := (hd.hasFDerivAt.comp p.2 e).clm_apply hw
  have hl := ((a.dlift hξ).hasFDerivAt.comp p hf.hasFDerivAt).comp p.2 e
  have he : ((lift G H ξ ∘ F) ∘ fun y => (p.1,y)) =ᶠ[𝓝 p.2]
      fun y => fderiv ℝ F (p.1,y) (ξ p.1, Z F G H p.1 (ξ p.1) y) := by
    filter_upwards [e.continuousAt.tendsto.eventually a.gf,
      e.continuousAt.tendsto.eventually a.forward] with y hy hfy
    simp only [Function.comp_apply, lift, proj, hy]
    exact (hfy (ξ p.1)).symm
  have ha := hl.unique (hr.congr_of_eventuallyEq he)
  have hx := congrArg (fun L : V →L[ℝ] X => L v) ha
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.flip_apply, zero_apply] at hx
  unfold vert
  rw [(a.smoothF.isSymmSndFDerivAt (by simp)).eq (ξ p.1, Z F G H p.1 (ξ p.1) p.2) (0,v)]
  exact hx

theorem ChartAt.pull_derivative (a : ChartAt F G H p)
    (hT : DifferentiableAt ℝ T (F p)) (v w : V) (e : B × V) :
    DifferentiableAt ℝ (fun q => pull F T q v w) p ∧
    fderiv ℝ (fun q => pull F T q v w) p e =
      fderiv ℝ T (F p) (fderiv ℝ F p e) (vert F p v) (vert F p w) +
      T (F p) (fderiv ℝ (fderiv ℝ F) p e (0,v)) (vert F p w) +
      T (F p) (vert F p v) (fderiv ℝ (fderiv ℝ F) p e (0,w)) := by
  have hf := a.smoothF.differentiableAt (by simp)
  have hd := (a.smoothF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hv := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (0,v) p)
  have hw := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (0,w) p)
  have h := ((hT.hasFDerivAt.comp p hf.hasFDerivAt).clm_apply hv).clm_apply hw
  refine ⟨h.differentiableAt, ?_⟩
  unfold pull vert
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add]
  ring

theorem direction_split {R : B × V → ℝ} (h : DifferentiableAt ℝ R p) (u : B) (z : V) :
    fderiv ℝ R p (u,z) = fderiv ℝ (fun t => R (t,p.2)) p.1 u +
      fderiv ℝ (fun y => R (p.1,y)) p.2 z := by
  have hb := h.hasFDerivAt.comp (f := fun t => (t,p.2)) p.1
    (hasFDerivAt_prodMk_left p.1 p.2)
  have hy := h.hasFDerivAt.comp (f := fun y => (p.1,y)) p.2
    (hasFDerivAt_prodMk_right p.1 p.2)
  simp only [Function.comp_def] at hb hy
  rw [hb.fderiv, hy.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  simp

theorem ChartAt.identity (a : ChartAt F G H p)
    (hT : DifferentiableAt ℝ T (F p)) (hξ : DifferentiableAt ℝ ξ p.1)
    {A C : X → X} (hA : DifferentiableAt ℝ A (F p)) (hC : DifferentiableAt ℝ C (F p))
    (v w : V) (ev : A (F p) = vert F p v) (ew : C (F p) = vert F p w) :
    lie T (lift G H ξ) A C (F p) =
      fderiv ℝ (fun t => pull F T (t,p.2) v w) p.1 (ξ p.1) +
      fibreLie (fun y => pull F T (p.1,y)) (Z F G H p.1 (ξ p.1)) p.2 v w := by
  have ⟨hd,he⟩ := a.pull_derivative hT v w (ξ p.1,Z F G H p.1 (ξ p.1) p.2)
  have hh : lift G H ξ (F p) = H (F p) (ξ p.1) := by
    unfold lift proj
    rw [a.gf.self_of_nhds]
  rw [a.forward.self_of_nhds (ξ p.1), direction_split hd] at he
  rw [tensorial hT hA hC, ev, ew, a.lift_derivative hξ v, a.lift_derivative hξ w, hh]
  unfold fibreLie lieBracket
  rw [← add_sub_assoc, ← add_sub_assoc, he]
  simp only [pull, vert, fderiv_const_apply, zero_apply, zero_sub, map_add, add_apply,
    show ∀ z : V, ((0 : B), -z) = -(0,z) by intro z; simp, map_neg, neg_apply]
  ring

theorem ChartAt.backward (a : ChartAt F G H p) :
    ∀ᶠ q in 𝓝 p, ∀ e, fderiv ℝ G (F q) (fderiv ℝ F q e) = e := by
  filter_upwards [a.nearby, eventually_eventually_nhds.mpr a.gf] with q hq he
  obtain ⟨hf,hg,_⟩ := hq
  have h := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 q] G ∘ F from he.mono fun _ hi => hi.symm)
  intro e
  have hi := congrArg (fun L : B × V →L[ℝ] B × V => L e) h.fderiv.symm
  simp only [ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply] at hi
  exact hi

/-- The vertical directions of the chart cover exactly the kernel of dπ. -/
theorem ChartAt.kernel (a : ChartAt F G H p) (w : X) :
    fderiv ℝ (proj G) (F p) w = 0 ↔ ∃ v, w = vert F p v := by
  have hg := a.smoothG.differentiableAt (by simp)
  unfold proj
  rw [hg.hasFDerivAt.fst.fderiv]
  change (fderiv ℝ G (F p) w).1 = 0 ↔ _
  constructor
  · intro hw
    have hf : DifferentiableAt ℝ F (G (F p)) := by
      rw [a.gf.self_of_nhds]
      exact a.smoothF.differentiableAt (by simp)
    have he := (hf.hasFDerivAt.comp (F p) hg.hasFDerivAt).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 (F p)] F ∘ G from a.fg.mono fun _ hi => hi.symm)
    have hi := congrArg (fun L : X →L[ℝ] X => L w) he.fderiv
    simp only [a.gf.self_of_nhds, ContinuousLinearMap.comp_apply, fderiv_id,
      ContinuousLinearMap.id_apply] at hi
    refine ⟨(fderiv ℝ G (F p) w).2, ?_⟩
    exact hi.trans (congrArg (fderiv ℝ F p) (Prod.ext hw rfl))
  · rintro ⟨v,rfl⟩
    unfold vert
    rw [a.backward.self_of_nhds]

def VerticalAt (G : X → B × V) (A : X → X) (x : X) : Prop :=
  DifferentiableAt ℝ A x ∧ ∀ᶠ z in 𝓝 x, fderiv ℝ (proj G) z (A z) = 0

theorem ChartAt.extend (a : ChartAt F G H p) (v : V) :
    ∃ A, VerticalAt G A (F p) ∧ A (F p) = vert F p v := by
  let A := fun x => vert F (G x) v
  have he := a.gf.self_of_nhds
  refine ⟨A, ⟨?_, ?_⟩, by simp only [A,he]⟩
  · have hd : DifferentiableAt ℝ (fderiv ℝ F) (G (F p)) := by
      rw [he]
      exact (a.smoothF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    exact (hd.comp (F p) (a.smoothG.differentiableAt (by simp))).clm_apply
      (differentiableAt_const (0,v))
  · have ht : Tendsto G (𝓝 (F p)) (𝓝 p) := by
      simpa only [he] using a.smoothG.continuousAt.tendsto
    filter_upwards [ht.eventually a.backward, a.fg, a.smoothG.eventually (by simp)]
      with x hx hf hg
    unfold proj
    rw [(hg.differentiableAt (by simp)).hasFDerivAt.fst.fderiv]
    change (fderiv ℝ G x (fderiv ℝ F (G x) (0,v))).1 = 0
    specialize hx (0,v)
    rw [hf] at hx
    rw [hx]

def PreservesAt (G : X → B × V) (H : X → B →L[ℝ] X) (T : Cov X) (x : X) : Prop :=
  ∀ ξ : B → B, DifferentiableAt ℝ ξ (proj G x) →
  ∀ A C : X → X, VerticalAt G A x → VerticalAt G C x → lie T (lift G H ξ) A C x = 0

theorem ChartAt.constant_identity (a : ChartAt F G H p)
    (hT : DifferentiableAt ℝ T (F p)) (hξ : DifferentiableAt ℝ ξ p.1)
    {A C : X → X} (hA : DifferentiableAt ℝ A (F p)) (hC : DifferentiableAt ℝ C (F p))
    (v w : V) (ev : A (F p) = vert F p v) (ew : C (F p) = vert F p w)
    {R : V → V → V → ℝ} (hr : ∀ᶠ q in 𝓝 p, ∀ v w, pull F T q v w = R q.2 v w) :
    lie T (lift G H ξ) A C (F p) = fibreLie R (Z F G H p.1 (ξ p.1)) p.2 v w := by
  have eb : (fun t => pull F T (t,p.2) v w) =ᶠ[𝓝 p.1] (fun _ => R p.2 v w) :=
    ((hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2).continuousAt.tendsto.eventually hr).mono
      fun _ hi => hi v w
  have ey : (fun y => pull F T (p.1,y) v w) =ᶠ[𝓝 p.2] (fun y => R y v w) :=
    ((hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).continuousAt.tendsto.eventually hr).mono
      fun _ hi => hi v w
  rw [a.identity hT hξ hA hC v w ev ew, eb.fderiv_eq]
  unfold fibreLie
  rw [ey.fderiv_eq]
  simp only [fderiv_const_apply, zero_apply, zero_add, Prod.mk.eta, hr.self_of_nhds]

theorem ChartAt.preserves_iff (a : ChartAt F G H p) (hT : DifferentiableAt ℝ T (F p))
    {R : V → V → V → ℝ} (hr : ∀ᶠ q in 𝓝 p, ∀ v w, pull F T q v w = R q.2 v w) :
    PreservesAt G H T (F p) ↔ ∀ u v w, fibreLie R (Z F G H p.1 u) p.2 v w = 0 := by
  constructor
  · intro h u v w
    obtain ⟨A,hA,ev⟩ := a.extend v
    obtain ⟨C,hC,ew⟩ := a.extend w
    have he := a.constant_identity hT (differentiableAt_const u) hA.1 hC.1 v w ev ew hr
    exact he.symm.trans (h (fun _ => u) (differentiableAt_const u) A C hA hC)
  · intro h ξ hξ A C hA hC
    obtain ⟨v,ev⟩ := (a.kernel (A (F p))).mp hA.2.self_of_nhds
    obtain ⟨w,ew⟩ := (a.kernel (C (F p))).mp hC.2.self_of_nhds
    unfold proj at hξ
    rw [a.gf.self_of_nhds] at hξ
    exact (a.constant_identity hT hξ hA.1 hC.1 v w ev ew hr).trans (h (ξ p.1) v w)

/-- Pointwise moving-chart formula and unitary-chart criterion. Quantifying
over p gives the preservation equivalence throughout a trivialisation.
The lifting equation, bracket verticality and existence of test fields
are conclusions, so none are extra assumptions on the splitting. -/
theorem verticalLieDerivative_in_moving_charts (a : ChartAt F G H p)
    (hT : DifferentiableAt ℝ T (F p)) :
    (∀ u, fderiv ℝ F p (u,Z F G H p.1 u p.2) = H (F p) u) ∧
    (∀ v, ∃ A, VerticalAt G A (F p) ∧ A (F p) = vert F p v) ∧
    (∀ ξ : B → B, DifferentiableAt ℝ ξ p.1 →
      ∀ A : X → X, VerticalAt G A (F p) →
        fderiv ℝ (proj G) (F p) (lieBracket ℝ (lift G H ξ) A (F p)) = 0) ∧
    (∀ ξ : B → B, DifferentiableAt ℝ ξ p.1 →
      ∀ A C : X → X, VerticalAt G A (F p) → VerticalAt G C (F p) →
      ∀ v w : V, A (F p) = vert F p v → C (F p) = vert F p w →
        lie T (lift G H ξ) A C (F p) =
          fderiv ℝ (fun t => pull F T (t,p.2) v w) p.1 (ξ p.1) +
          fibreLie (fun y => pull F T (p.1,y)) (Z F G H p.1 (ξ p.1)) p.2 v w) ∧
    (∀ R : V → V → V → ℝ, (∀ᶠ q in 𝓝 p, ∀ v w, pull F T q v w = R q.2 v w) →
      (PreservesAt G H T (F p) ↔ ∀ u v w, fibreLie R (Z F G H p.1 u) p.2 v w = 0)) :=
  ⟨a.forward.self_of_nhds, a.extend, fun _ hξ _ hA => a.bracket hξ hA.1 hA.2,
   fun _ hξ _ _ hA hC => a.identity hT hξ hA.1 hC.1,
   fun _ hr => a.preserves_iff hT hr⟩

end NonlinearHodge.PaperGeometry.MovingVertical
