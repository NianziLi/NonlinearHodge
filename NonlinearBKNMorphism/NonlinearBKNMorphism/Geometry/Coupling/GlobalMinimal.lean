import NonlinearBKNMorphism.Geometry.Coupling.GlobalDescent
import NonlinearBKNMorphism.Geometry.Coupling.Closed

/-!
# Global minimal coupling

For the submersion f, horizontal lifts L and the curvature Hamiltonian M
are given on the total space. The hypotheses on each product chart
identify the local horizontal vector fields and impose the Hamiltonian
equation on the vertical derivative of M. The only connectedness used
is that of the fibers and small balls inside fiber coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Subfibrations VectorField
open scoped Manifold ContDiff Topology

variable {A B C V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X S : Type*}
    [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace S] [ChartedSpace B S]


variable {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}
    {L : X → B →L[ℝ] A} {M : X → Coupling.TwoForm B}

/-- Lift both arguments of a form by the horizontal splitting. -/
def block (W : Subfibrations.TwoForm A X) (L : X → B →L[ℝ] A) (x : X) :
    Coupling.TwoForm B := (val W x).compContinuousLinearMap (L x)

/-- A section of the pullback of the base two-form bundle, evaluated
as a horizontal two-form on the total space. -/
def total (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    {X : Type*} [TopologicalSpace X] [ChartedSpace A X]
    (f : X → S) (K : X → Coupling.TwoForm B) : Subfibrations.TwoForm A X :=
  fun x => (K x).compContinuousLinearMap (D A B f x)

theorem eval_comp {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (Ω : Coupling.TwoForm T) (R : B →L[ℝ] T) (a b : B) :
    Ω.compContinuousLinearMap R ![a,b] = Ω ![R a,R b] := by
  change Ω (R ∘ ![a,b]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem plot_eval (p : C → X) (t a b : C) :
    plot W p t ![a,b] = val W (p t) ![D C A p t a,D C A p t b] :=
  val_pull p W t a b

theorem total_horizontal (K : X → Coupling.TwoForm B) :
    Horizontal B f (total A f K) := by
  intro x u v hv
  change (K x).compContinuousLinearMap (D A B f x) ![u,v] = 0
  rw [eval_comp, hv]
  exact (K x).map_coord_zero 1 rfl

/-- The Hamiltonian for a fixed pair of base coordinate fields. -/
def potential (c : Box A B V f s) (M : X → Coupling.TwoForm B)
    (a b : B) (t : B × V) : ℝ :=
  M (c.p t) ![D B B c.j t.1 a, D B B c.j t.1 b]

/-- Horizontal lifts in a product chart and the vertical Hamiltonian
equation. The lift condition uses the actual derivative of the chart.
Neither fiberwise constancy nor closedness of the correction is assumed. -/
structure Hamiltonian (c : Box A B V f s) (W : Subfibrations.TwoForm A X)
    (L : X → B →L[ℝ] A) (M : X → Coupling.TwoForm B) where
  H : B → B × V → B × V
  diff : ∀ a, DifferentiableOn ℝ (H a) (c.O ×ˢ c.Df)
  proj : ∀ a t, t ∈ c.O ×ˢ c.Df → (H a t).1 = a
  lift : ∀ a t, t ∈ c.O ×ˢ c.Df →
    D (B × V) A c.p t (H a t) = L (c.p t) (D B B c.j t.1 a)
  regular : ∀ a b, DifferentiableOn ℝ (potential c M a b) (c.O ×ˢ c.Df)
  ham : ∀ a b t, t ∈ c.O ×ˢ c.Df → ∀ v : B × V, v.1 = 0 →
    fderiv ℝ (potential c M a b) t v =
      -plot W c.p t ![lieBracket ℝ (H a) (H b) t,v]

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

namespace Hamiltonian

variable {c : Box A B V f s} (h : Hamiltonian c W L M)

theorem pair (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : SmoothTwo W) (hc : ClosedTwo W)
    (orth : ∀ x a v, D A B f x v = 0 → val W x ![L x a,v] = 0)
    (a b : B) :
    HorizontalPair (ContinuousLinearMap.fst ℝ B V) (plot W c.p) (h.H a) (h.H b)
      (c.O ×ˢ c.Df) := by
  have ho := c.openO.prod c.openDf
  obtain ⟨hw,hd⟩ := smooth_closed_plot hs hc ho c.smooth
  have o (u : B) (t : B × V) (ht : t ∈ c.O ×ˢ c.Df) (v : B × V) (hv : v.1 = 0) :
      plot W c.p t ![h.H u t,v] = 0 := by
    rw [plot_eval, h.lift u t ht]
    apply orth
    rw [c.projection_derivative hf t ht, hv, map_zero]
  exact ⟨ho,hw.differentiableOn (by simp),hd,h.diff a,h.diff b,⟨a,h.proj a⟩,⟨b,h.proj b⟩,
    o a,o b⟩

include h in
theorem local_sum (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : SmoothTwo W) (hc : ClosedTwo W)
    (orth : ∀ x a v, D A B f x v = 0 → val W x ![L x a,v] = 0)
    (z w : V) (hz : z ∈ c.Df) (hw : w ∈ c.Df) :
    (block W L + M) (c.lift z s) = (block W L + M) (c.lift w s) := by
  have hk := (c.sectionSmooth.contMDiffAt (c.baseOpen.mem_nhds c.mem)).mdifferentiableAt
    (by simp)
  have hj := (c.parametrization.contMDiffAt
    (c.openO.mem_nhds (c.sectionMap c.mem))).mdifferentiableAt (by simp)
  have d := (c.right.eventuallyEq_of_mem (c.baseOpen.mem_nhds c.mem)).mfderiv_eq
    (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp s hj hk, mfderiv_id] at d
  have dj (a : B) : D B B c.j (c.k s) (D B B c.k s a) = a := DFunLike.congr_fun d a
  apply two_ext
  intro u v
  let a := D B B c.k s u
  let b := D B B c.k s v
  let i := fun t : V => (c.k s,t)
  have hi : DifferentiableOn ℝ i c.Df :=
    ((differentiable_const _).prodMk differentiable_id).differentiableOn
  obtain ⟨Z,hZ,_⟩ := (h.pair hf hs hc orth a b).correction c.openDf c.connected hi
    (fun _ ht => ⟨c.sectionMap c.mem,ht⟩) (s := c.k s) (fun _ _ => rfl)
    (h.regular a b) (h.ham a b)
  have eq (y : V) (hy : y ∈ c.Df) : (block W L + M) (c.lift y s) ![u,v] = Z := by
    have ht : i y ∈ c.O ×ˢ c.Df := ⟨c.sectionMap c.mem,hy⟩
    have hz' := hZ y hy
    unfold pairing potential at hz'
    rw [plot_eval, h.lift a _ ht, h.lift b _ ht] at hz'
    dsimp only [i,a,b] at hz'
    rw [dj u, dj v] at hz'
    change (val W (c.p (c.k s,y))).compContinuousLinearMap (L (c.p (c.k s,y))) ![u,v] +
      M (c.p (c.k s,y)) ![u,v] = Z
    rw [eval_comp, hz']
    ring
  exact (eq z hz).trans (eq w hw).symm

end Hamiltonian

/-- Every point has a patch carrying the horizontal lifts and the
Hamiltonian equation. The chart may depend on the point. -/
def HamiltonianCover (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → S) (W : Subfibrations.TwoForm A X) (L : X → B →L[ℝ] A)
    (M : X → Coupling.TwoForm B) : Prop :=
  ∀ s (x : {x : X // f x = s}), ∃ c : Box A B V f s,
    Nonempty (Hamiltonian c W L M) ∧ ∀ᶠ y in 𝓝 x, ∃ z ∈ c.Df, c.lift z s = y.val

/-- Minimal coupling on all of X. The smoothness hypotheses concern
the two horizontal forms before descent. No assumption of parallelism
or of closedness of either horizontal summand is needed. -/
theorem minimal_coupling (P : Submersion A B V f)
    (hs : SmoothTwo W) (hc : ClosedTwo W)
    (orth : ∀ x a v, D A B f x v = 0 → val W x ![L x a,v] = 0)
    (hL : SmoothTwo (total A f (block W L))) (hM : SmoothTwo (total A f M))
    (cover : HamiltonianCover V f W L M) :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ∀ x a b,
      val W x ![L x a,L x b] + M x ![a,b] = val ζ (f x) ![a,b] := by
  let K := block W L + M
  have loc (s : S) : IsLocallyConstant (fun x : {x : X // f x = s} => K x.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨c,⟨h⟩,hcov⟩ := cover s x
    obtain ⟨w,hw,hx⟩ := hcov.self_of_nhds
    filter_upwards [hcov] with y hy
    obtain ⟨z,hz,hy⟩ := hy
    rw [← hy, ← hx]
    exact h.local_sum P.smooth hs hc orth z w hz hw
  choose r hr using P.surjective
  let ζ : Subfibrations.TwoForm B S := fun s => K (r s)
  have eq (x : X) : K x = val ζ (f x) := by
    let _ := P.connected (f x)
    exact (loc (f x)).apply_eq_of_preconnectedSpace ⟨x,rfl⟩ ⟨r (f x),hr (f x)⟩
  have he : total A f K = pullTwo A f ζ := by
    funext x
    change (K x).compContinuousLinearMap (D A B f x) =
      (val ζ (f x)).compContinuousLinearMap (D A B f x)
    rw [eq]
  have hK : SmoothTwo (total A f K) := by
    have e : SmoothTwo (total A f (block W L) + (1:ℝ) • total A f M) := hL.addScaled hM 1
    have heq : total A f K = total A f (block W L) + total A f M := by
      funext x
      apply two_ext (A := A)
      intro a b
      rfl
    rw [one_smul, ← heq] at e
    exact @e
  have sm : SmoothTwo ζ := (regularity_of_pull (total_horizontal K) P.smooth P.sections hK he).1
  have key (x : X) (a b : B) :
      val W x ![L x a,L x b] + M x ![a,b] = val ζ (f x) ![a,b] := by
    rw [← eq, ← eval_comp (val W x) (L x)]
    rfl
  refine ⟨ζ,⟨sm,key⟩,?_⟩
  intro η hη
  funext s
  apply two_ext (A := B)
  intro a b
  have h := (hη.2 (r s) a b).symm.trans (key (r s) a b)
  rwa [hr s] at h

omit [FiniteDimensional ℝ V] in
/-- It suffices to test closedness on one smooth parametrization with
local right inverse near each base point. -/
theorem closed_of_local {ζ : Subfibrations.TwoForm B S} (hs : SmoothTwo ζ)
    (test : ∀ s : S, ∃ c : Box A B V f s, extDeriv (plot ζ c.j) (c.k s) = 0) :
    ClosedTwo ζ := by
  intro n p U ho hp x hx
  obtain ⟨c,hc⟩ := test (p x)
  let q := c.k ∘ p
  let R := U ∩ p ⁻¹' c.base
  have hr : IsOpen R := hp.continuousOn.isOpen_inter_preimage ho c.baseOpen
  have hx' : x ∈ R := ⟨hx,c.mem⟩
  have hq : ContDiffOn ℝ ∞ q R :=
    contMDiffOn_iff_contDiffOn.mp
      (c.sectionSmooth.comp (hp.mono inter_subset_left) inter_subset_right)
  have hq' := hq.contDiffAt (hr.mem_nhds hx')
  have e : onPlot ζ p =ᶠ[𝓝 x]
      (fun y => (plot ζ c.j (q y)).compContinuousLinearMap (fderiv ℝ q y)) := by
    filter_upwards [hr.mem_nhds hx'] with y hy
    have ej : c.j ∘ q =ᶠ[𝓝 y] p := by
      filter_upwards [hr.mem_nhds hy] with t ht
      exact c.right ht.2
    have he : plot ζ p y = plot ζ (c.j ∘ q) y := by
      have hd : D (Fin n → ℝ) B (c.j ∘ q) y = D (Fin n → ℝ) B p y :=
        ej.mfderiv_eq (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ,B))
      apply two_ext
      intro a b
      rw [plot_eval, plot_eval, hd, ej.eq_of_nhds]
    exact he.trans (plot_comp ζ ((c.parametrization.contMDiffAt
      (c.openO.mem_nhds (c.sectionMap hy.2))).mdifferentiableAt (by simp))
      ((hq.contDiffAt (hr.mem_nhds hy)).differentiableAt (by simp)))
  have hζ := (regularity_plot hs c.openO c.parametrization).1
  have hdx : DifferentiableAt ℝ (plot ζ c.j) (q x) :=
    (hζ.contDiffAt (c.openO.mem_nhds (c.sectionMap c.mem))).differentiableAt (by simp)
  have g := extDeriv_pullback hdx hq' (by simp [minSmoothness]; infer_instance)
  rw [e.extDeriv_eq, g]
  change (extDeriv (plot ζ c.j) (c.k (p x))).compContinuousLinearMap _ = _
  rw [hc]
  exact ContinuousAlternatingMap.ext fun _ => rfl

/-- Parallelism on curvature brackets. G represents fields over the
whole trivializing neighborhood of the base. The comoment on vertical
fields need only be extended additively to the generated Lie ring.
This avoids imposing locality of a normalized Hamiltonian potential
on small open subsets of a fiber. -/
def Hamiltonian.Parallel {c : Box A B V f s} (h : Hamiltonian c W L M)
    {G : Type*} [LieRing G] (lift : B → G) (μ : G →+ (B × V → ℝ)) : Prop :=
  ∀ t ∈ c.O ×ˢ c.Df, ∀ a b d,
    fderiv ℝ (potential c M b d) t (h.H a t) =
      μ ⁅lift a, ⁅lift b, lift d⁆⁆ t

theorem Hamiltonian.local_closed {c : Box A B V f s} (h : Hamiltonian c W L M)
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : SmoothTwo W) (hc : ClosedTwo W)
    (orth : ∀ x a v, D A B f x v = 0 → val W x ![L x a,v] = 0)
    {ζ : Subfibrations.TwoForm B S} (hζ : SmoothTwo ζ)
    (he : ∀ x a b, val W x ![L x a,L x b] + M x ![a,b] = val ζ (f x) ![a,b])
    {G : Type*} [LieRing G] {lift : B → G} {μ : G →+ (B × V → ℝ)}
    (parallel : h.Parallel lift μ) : extDeriv (plot ζ c.j) (c.k s) = 0 := by
  obtain ⟨z,hz⟩ := c.connected.nonempty
  let t := (c.k s,z)
  have ht : t ∈ c.O ×ˢ c.Df := ⟨c.sectionMap c.mem,hz⟩
  have hn := (c.openO.prod c.openDf).mem_nhds ht
  have hd := ((regularity_plot hζ c.openO c.parametrization).1.contDiffAt
    (c.openO.mem_nhds (c.sectionMap c.mem))).differentiableAt (by simp)
  let π := ContinuousLinearMap.fst ℝ B V
  have P := h.pair hf hs hc orth
  have d (a b e : B) :
      fderiv ℝ (fun x => plot ζ c.j x ![b,e]) (c.k s) a =
        fderiv ℝ (pairing (plot W c.p) (h.H b) (h.H e)) t (h.H a t) +
        μ ⁅lift a, ⁅lift b, lift e⁆⁆ t := by
    have eq : ((fun x => plot ζ c.j x ![b,e]) ∘ π) =ᶠ[𝓝 t]
        pairing (plot W c.p) (h.H b) (h.H e) + potential c M b e := by
      filter_upwards [hn] with y hy
      have p : f (c.p y) = c.j y.1 := c.projection hy
      change plot ζ c.j y.1 ![b,e] =
        plot W c.p y ![h.H b y,h.H e y] + M (c.p y) ![D B B c.j y.1 b,D B B c.j y.1 e]
      rw [plot_eval, plot_eval, h.lift b y hy, h.lift e y hy, he, p]
    have diff : DifferentiableAt ℝ (fun x => plot ζ c.j x ![b,e]) (π t) :=
      pairing_differentiable hd (differentiableAt_const b) (differentiableAt_const e)
    have g := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp t diff π.differentiableAt, π.fderiv,
      fderiv_add ((P b e).diff ht) ((h.regular b e).differentiableAt hn)] at g
    have v := DFunLike.congr_fun g (h.H a t)
    have proj : π (h.H a t) = a := h.proj a t ht
    rw [ContinuousLinearMap.comp_apply, proj, add_apply, parallel t ht] at v
    exact v
  apply ContinuousAlternatingMap.ext
  intro r
  let a := r 0
  let b := r 1
  let e := r 2
  have er : r = ![a,b,e] := by funext i; fin_cases i <;> rfl
  change extDeriv (plot ζ c.j) (c.k s) r = 0
  rw [er, extDeriv_constant_triple _ hd, d, d, d]
  have jac := congrArg (fun y => μ y t) (leibniz_lie (lift a) (lift b) (lift e))
  rw [← lie_skew ⁅lift a,lift b⁆ (lift e), map_add, map_neg, Pi.add_apply, Pi.neg_apply] at jac
  have h1 : plot W c.p t ![lieBracket ℝ (h.H a) (h.H b) t,h.H e t] = 0 := by
    rw [swap_two, (P b e).orthK t ht _ ((P a b).curvature_vertical ht), neg_zero]
  have h2 : plot W c.p t ![lieBracket ℝ (h.H a) (h.H e) t,h.H b t] = 0 := by
    rw [swap_two, (P a b).orthK t ht _ ((P a e).curvature_vertical ht), neg_zero]
  have h3 : plot W c.p t ![lieBracket ℝ (h.H b) (h.H e) t,h.H a t] = 0 := by
    rw [swap_two, (P a b).orthH t ht _ ((P b e).curvature_vertical ht), neg_zero]
  have cart := cartan_two ((P a b).smoothW.differentiableAt hn)
    ((h.diff a).differentiableAt hn) ((h.diff b).differentiableAt hn)
    ((h.diff e).differentiableAt hn)
  rw [(P a b).closed t ht, h1, h2, h3, sub_zero, add_zero, sub_zero] at cart
  change (0 : ℝ) = _ at cart
  linarith only [jac, cart]

/-- In the parallel case a single compatible chart over each base
point suffices to prove closedness of the global correction. -/
theorem minimal_closed (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : SmoothTwo W) (hc : ClosedTwo W)
    (orth : ∀ x a v, D A B f x v = 0 → val W x ![L x a,v] = 0)
    {ζ : Subfibrations.TwoForm B S} (hζ : SmoothTwo ζ)
    (he : ∀ x a b, val W x ![L x a,L x b] + M x ![a,b] = val ζ (f x) ![a,b])
    {G : S → Type*} [∀ s, LieRing (G s)]
    (parallel : ∀ s, ∃ (c : Box A B V f s) (h : Hamiltonian c W L M)
        (lift : B → G s) (μ : G s →+ (B × V → ℝ)), h.Parallel lift μ) :
    ClosedTwo ζ := by
  apply closed_of_local (A := A) (V := V) (f := f) hζ
  intro s
  obtain ⟨c,h,lift,μ,hp⟩ := parallel s
  exact ⟨c,h.local_closed hf hs hc orth hζ he hp⟩

end NonlinearBKNMorphism.Coupling.Global

