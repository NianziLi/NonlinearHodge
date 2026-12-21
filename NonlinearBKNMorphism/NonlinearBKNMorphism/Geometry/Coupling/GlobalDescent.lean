import NonlinearBKNMorphism.Geometry.Coupling.GlobalBox

/-!
# Global descent of horizontal closed forms

A small product chart of a submersion supplies a smooth family of local
sections. By Cartan's formula the restrictions of a horizontal closed form
to these sections agree. Connectedness then propagates the equality along
the entire fiber. No global section is chosen.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Subfibrations
open scoped Manifold ContDiff Topology

variable {A B C V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M X S : Type*} [TopologicalSpace M] [ChartedSpace C M]
    [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace S] [ChartedSpace B S]

/-- A smooth surjection with connected fibers in submersion coordinates.
For each point of a fiber the image of one product patch contains a
neighborhood *in the fiber*. A fibration over a whole trivializing open
is stronger than necessary. -/
structure Submersion (A B V : Type*)
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X S : Type*} [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace S] [ChartedSpace B S]
    (f : X → S) : Prop where
  smooth : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f
  surjective : Function.Surjective f
  connected : ∀ s, PreconnectedSpace {x : X // f x = s}
  charts : ∀ s (x : {x : X // f x = s}), ∃ c : Box A B V f s,
    ∀ᶠ y in 𝓝 x, ∃ z ∈ c.Df, c.lift z s = y.val

namespace Submersion

variable {f : X → S} (P : Submersion A B V f)
include P

theorem sections : LocalSections A B f := by
  intro s
  obtain ⟨x,hx⟩ := P.surjective s
  obtain ⟨c,_⟩ := P.charts s ⟨x,hx⟩
  obtain ⟨z,hz⟩ := c.connected.nonempty
  exact ⟨c.lift z,c.base,c.baseOpen,c.mem,c.smooth_lift z hz,c.right_lift z hz⟩

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

/-- The locus of agreement with a proposed descended form is both open
and closed on the fiber. No regularity of the proposed form is needed. -/
theorem agreement {Ω : Subfibrations.TwoForm A X}
    (hs : SmoothTwo Ω) (hc : ClosedTwo Ω) (hh : Horizontal B f Ω)
    (η : Subfibrations.TwoForm B S) (s : S) :
    IsLocallyConstant (fun x : {x : X // f x = s} =>
      val Ω x.val = val (pullTwo A f η) x.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨c,cover⟩ := P.charts s x
  obtain ⟨w,hw,hx⟩ := cover.self_of_nhds
  have test (z : V) (hz : z ∈ c.Df) :=
    along_section hh P.smooth ((c.smooth_lift z hz).contMDiffAt
      (c.baseOpen.mem_nhds c.mem)) ((c.right_lift z hz).eventuallyEq_of_mem
      (c.baseOpen.mem_nhds c.mem)) η
  filter_upwards [cover] with y hy
  obtain ⟨z,hz,hy⟩ := hy
  apply propext
  rw [← hy, ← hx, test z hz, test w hw, c.lift_independent hh P.smooth hs hc z w hz hw]

/-- Global descent of a closed horizontal two-form along a smooth
surjection admitting local submersion coordinates with connected fibers. -/
theorem descend_horizontal {Ω : Subfibrations.TwoForm A X}
    (hs : SmoothTwo Ω) (hc : ClosedTwo Ω) (hh : Horizontal B f Ω) :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Ω = pullTwo A f η := by
  choose σ U ho mem smooth right using P.sections
  let η : Subfibrations.TwoForm B S := fun s => pullTwo B (σ s) Ω s
  have eq : Ω = pullTwo A f η := by
    funext x
    let s := f x
    let _ := P.connected s
    have g := (right s).eventuallyEq_of_mem ((ho s).mem_nhds (mem s))
    have h0 : val Ω (σ s s) = val (pullTwo A f η) (σ s s) :=
      (along_section hh P.smooth ((smooth s).contMDiffAt ((ho s).mem_nhds (mem s))) g η).mpr rfl
    have e := (P.agreement hs hc hh η s).apply_eq_of_preconnectedSpace
      ⟨σ s s,g.eq_of_nhds⟩ ⟨x,rfl⟩
    exact e.mp h0
  obtain ⟨sm,cl⟩ := smooth_closed_of_pull hh P.smooth P.sections hs hc eq
  exact ⟨η,⟨sm,cl,eq⟩,fun _ h => unique_of_pull hh P.smooth P.sections h.2.2 eq⟩

end Submersion

/-- If two extensions have the same vertical part and common horizontal
lifts, their difference annihilates every vertical vector. -/
theorem horizontal_difference {f : X → S}
    {W₀ W₁ : Subfibrations.TwoForm A X}
    (lift : ∀ x b, ∃ h, D A B f x h = b ∧ ∀ v, D A B f x v = 0 →
      val W₀ x ![h,v] = 0 ∧ val W₁ x ![h,v] = 0)
    (same : ∀ x u v, D A B f x u = 0 → D A B f x v = 0 →
      val W₀ x ![u,v] = val W₁ x ![u,v]) : Horizontal B f (W₁ - W₀) := by
  intro x u v hv
  obtain ⟨h,he,h0⟩ := lift x (D A B f x u)
  have hu : D A B f x (u-h) = 0 := by rw [map_sub, he, sub_self]
  have split (W : Subfibrations.TwoForm A X) :
      val W x ![u,v] = val W x ![u-h,v] + val W x ![h,v] := by
    simpa only [sub_add_cancel] using add_left_two (val W x) (u-h) h v
  change val W₁ x ![u,v] - val W₀ x ![u,v] = 0
  rw [split W₁, split W₀, same x _ _ hu hv, (h0 v hv).1, (h0 v hv).2, sub_self]

theorem same_connection [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {f : X → S} (P : Submersion A B V f)
    {W₀ W₁ : Subfibrations.TwoForm A X} (hs₀ : SmoothTwo W₀) (hs₁ : SmoothTwo W₁)
    (hc₀ : ClosedTwo W₀) (hc₁ : ClosedTwo W₁)
    (lift : ∀ x b, ∃ h, D A B f x h = b ∧ ∀ v, D A B f x v = 0 →
      val W₀ x ![h,v] = 0 ∧ val W₁ x ![h,v] = 0)
    (same : ∀ x u v, D A B f x u = 0 → D A B f x v = 0 →
      val W₀ x ![u,v] = val W₁ x ![u,v]) :
    ∃! η : Subfibrations.TwoForm B S,
      SmoothTwo η ∧ ClosedTwo η ∧ W₁ - W₀ = pullTwo A f η := by
  have hs : SmoothTwo (W₁ - W₀) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ W₀]
    exact hs₁.addScaled hs₀ (-1)
  have hc : ClosedTwo (W₁ - W₀) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ W₀]
    exact hc₁.addScaled hc₀ hs₁ hs₀ (-1)
  exact P.descend_horizontal hs hc (horizontal_difference lift same)

/-- No complex-linearity of the chosen section is required to descend type. -/
theorem type_eleven {f : X → S} (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (sec : LocalSections A B f)
    {I : AlmostComplex A X} {J : AlmostComplex B S} (hol : PseudoHolomorphic I J f)
    {η : Subfibrations.TwoForm B S} (typ : TypeEleven I (pullTwo A f η)) :
    TypeEleven J η := by
  let T : S → B → B := fun s v => J.J s v
  let Q : X → A → A := fun x v => I.J x v
  have hhol (x : X) (a : A) : D A B f x (Q x a) = T (f x) (D A B f x a) := hol x a
  change ∀ (s : S) (a b : B), val η s ![T s a,T s b] = val η s ![a,b]
  intro s a b
  obtain ⟨σ,U,ho,hx,hσ,hr⟩ := sec s
  have h := hr.eventuallyEq_of_mem (ho.mem_nhds hx)
  have he : f (σ s) = s := h.eq_of_nhds
  have d := section_right hf (hσ.contMDiffAt (ho.mem_nhds hx)) h
  have e := typ (σ s) (D B A σ s a) (D B A σ s b)
  change val (pullTwo A f η) (σ s) ![Q (σ s) (D B A σ s a),Q (σ s) (D B A σ s b)] =
    val (pullTwo A f η) (σ s) ![D B A σ s a,D B A σ s b] at e
  rwa [val_pull, val_pull, hhol, hhol, d a, d b, he] at e


/-- Last assertion of Lemma 4.8. The two minimal-coupling identities
use the same curvature comoment M on the common horizontal lifts. -/
theorem corrected_independent {f : X → S} (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    {W₀ W₁ : Subfibrations.TwoForm A X}
    (L : X → B →L[ℝ] A) (lift : ∀ x b, D A B f x (L x b) = b)
    (orth : ∀ x b v, D A B f x v = 0 →
      val W₀ x ![L x b,v] = 0 ∧ val W₁ x ![L x b,v] = 0)
    (same : ∀ x u v, D A B f x u = 0 → D A B f x v = 0 →
      val W₀ x ![u,v] = val W₁ x ![u,v])
    (M : X → Coupling.TwoForm B) (ζ₀ ζ₁ : Subfibrations.TwoForm B S)
    (h₀ : ∀ x a b, val W₀ x ![L x a,L x b] + M x ![a,b] = val ζ₀ (f x) ![a,b])
    (h₁ : ∀ x a b, val W₁ x ![L x a,L x b] + M x ![a,b] = val ζ₁ (f x) ![a,b])
    {u : S → X} (hu : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ u) (hr : Function.RightInverse u f) :
    pullTwo B u W₁ - ζ₁ = pullTwo B u W₀ - ζ₀ := by
  have hh := horizontal_difference (fun x b => ⟨L x b,lift x b,orth x b⟩) same
  funext s
  apply two_ext (A := B)
  intro a b
  have e : f ∘ u =ᶠ[𝓝 s] id := Filter.Eventually.of_forall hr
  have d := section_right hf (hu s) e
  have h := horizontal_congr hh ((d a).trans (lift (u s) a).symm)
    ((d b).trans (lift (u s) b).symm)
  change val W₁ (u s) ![D B A u s a,D B A u s b] -
    val W₀ (u s) ![D B A u s a,D B A u s b] =
    val W₁ (u s) ![L (u s) a,L (u s) b] - val W₀ (u s) ![L (u s) a,L (u s) b] at h
  change val (pullTwo B u W₁) s ![a,b] - val ζ₁ s ![a,b] =
    val (pullTwo B u W₀) s ![a,b] - val ζ₀ s ![a,b]
  have h₀' := h₀ (u s) a b
  have h₁' := h₁ (u s) a b
  rw [hr s] at h₀' h₁'
  rw [val_pull, val_pull, ← h₀', ← h₁']
  linarith only [h]

theorem type_eleven_difference {f : X → S} (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (sec : LocalSections A B f)
    {I : AlmostComplex A X} {J : AlmostComplex B S} (hol : PseudoHolomorphic I J f)
    {W₀ W₁ : Subfibrations.TwoForm A X} (t₀ : TypeEleven I W₀) (t₁ : TypeEleven I W₁)
    {η : Subfibrations.TwoForm B S} (hη : W₁ - W₀ = pullTwo A f η) :
    TypeEleven J η := by
  apply type_eleven hf sec hol
  rw [← hη]
  intro x a b
  exact congrArg₂ (· - ·) (t₁ x a b) (t₀ x a b)

section ComplexBundle

open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214
universe u v w z

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (E × F) Z] [IsManifold 𝓘(ℝ, E × F) ∞ Z]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver E F Z N Y)

private theorem fiber_inverse {U : Set N} {e : OpenPartialHomeomorph Z (N × Y)}
    (tr : SmoothTrivialization (B := E) (V := F) P.f U e)
    {s : N} (hs : s ∈ U) (y : Y) : P.f (e.symm (s,y)) = s := by
  have h : (s,y) ∈ e.target := by rw [tr.target_eq]; exact ⟨hs,trivial⟩
  rw [← tr.over_base _ (e.map_target h), e.right_inv h]

theorem connected_fiber [ConnectedSpace Y] (s : N) :
    ConnectedSpace {x : Z // P.f x = s} := by
  obtain ⟨U,e,hs,tr⟩ := P.locallyTrivial s
  let g : Y → {x : Z // P.f x = s} := fun y => ⟨e.symm (s,y),fiber_inverse P tr hs y⟩
  have hc : Continuous g := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro y
    have h : (s,y) ∈ e.target := by rw [tr.target_eq]; exact ⟨hs,trivial⟩
    exact (e.continuousAt_symm h).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hsur : Function.Surjective g := by
    intro x
    have h : x.val ∈ e.source := by rw [tr.source_eq,mem_preimage,x.property]; exact hs
    refine ⟨(e x.val).2,Subtype.ext ?_⟩
    change e.symm (s,(e x.val).2) = x.val
    have eq : (s,(e x.val).2) = e x.val :=
      Prod.ext ((tr.over_base _ h).trans x.property).symm rfl
    exact (congrArg e.symm eq).trans (e.left_inv h)
  exact hsur.connectedSpace hc

variable [IsManifold 𝓘(ℝ,E) ∞ N]

/-- A connected fiber chart for the actual bundle projection of the first
paper. The neighborhood in the fiber is obtained from the forward
trivialization and a ball in a fiber chart. -/
theorem product_patch (s : N) (x : {x : Z // P.f x = s}) :
    ∃ c : Box (E × F) E F P.f s,
      ∀ᶠ y in 𝓝 x, ∃ z ∈ c.Df, c.lift z s = y.val := by
  obtain ⟨U,e,hs,tr⟩ := P.locallyTrivial s
  let k := chartAt E s
  let y₀ := (e x.val).2
  let l := chartAt F y₀
  let O := k.target ∩ k.symm ⁻¹' U
  have ho : IsOpen O := k.continuousOn_symm.isOpen_inter_preimage k.open_target tr.open_base
  have hk : s ∈ k.source := mem_chart_source E s
  have hl : y₀ ∈ l.source := mem_chart_source F y₀
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp l.open_target (l y₀) (l.map_source hl)
  let Df := Metric.ball (l y₀) r
  have hm : l y₀ ∈ Df := Metric.mem_ball_self hr
  have src (y : {x : Z // P.f x = s}) : y.val ∈ e.source := by
    rw [tr.source_eq, mem_preimage, y.property]
    exact hs
  let c : Box (E × F) E F P.f s := {
    base := k.source ∩ U
    baseOpen := k.open_source.inter tr.open_base
    mem := ⟨hk,hs⟩
    O := O
    openO := ho
    k := k
    j := k.symm
    sectionMap := fun _ h => ⟨k.map_source h.1, by
      rw [mem_preimage,k.left_inv h.1]; exact h.2⟩
    sectionSmooth := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := s)).mono inter_subset_left
    parametrization := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := s)).mono inter_subset_left
    right := fun _ h => k.left_inv h.1
    Df := Df
    openDf := Metric.isOpen_ball
    connected := (convex_ball _ _).isConnected ⟨_,hm⟩
    p := fun t => e.symm (k.symm t.1, l.symm t.2)
    smooth := (tr.inverse_smooth s y₀).mono (by
      intro t ht
      refine ⟨ht.1.1, hin ht.2, ?_⟩
      rw [tr.target_eq]
      exact ⟨ht.1.2,trivial⟩)
    projection := fun _ h => fiber_inverse P tr h.1.2 _
  }
  refine ⟨c,?_⟩
  have hy : ContinuousAt (fun y : {x : Z // P.f x = s} => (e y.val).2) x :=
    ((e.continuousAt (src x)).comp continuousAt_subtype_val).snd
  have hz : ContinuousAt (fun y : {x : Z // P.f x = s} => l (e y.val).2) x :=
    (l.continuousAt hl).comp hy
  filter_upwards [hy.preimage_mem_nhds (l.open_source.mem_nhds hl),
    hz.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hm)] with y hy' hz'
  refine ⟨l (e y.val).2,hz',?_⟩
  change e.symm (k.symm (k s), l.symm (l (e y.val).2)) = y.val
  rw [k.left_inv hk, l.left_inv hy']
  have eq : (s,(e y.val).2) = e y.val :=
    Prod.ext ((tr.over_base _ (src y)).trans y.property).symm rfl
  exact (congrArg e.symm eq).trans (e.left_inv (src y))

theorem bundle_submersion [ConnectedSpace Y] :
    Submersion (E × F) E F P.f :=
  ⟨P.smooth,P.surjective,fun s => (connected_fiber P s).toPreconnectedSpace,
    product_patch P⟩

theorem bundle_descent [ConnectedSpace Y]
    {Ω : Subfibrations.TwoForm (E × F) Z} (hs : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (hh : Horizontal E P.f Ω) :
    ∃! η : Subfibrations.TwoForm E N, SmoothTwo η ∧ ClosedTwo η ∧
      Ω = pullTwo (E × F) P.f η := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact (bundle_submersion P).descend_horizontal hs hc hh

theorem bundle_same_connection [ConnectedSpace Y]
    {W₀ W₁ : Subfibrations.TwoForm (E × F) Z} (hs₀ : SmoothTwo W₀) (hs₁ : SmoothTwo W₁)
    (hc₀ : ClosedTwo W₀) (hc₁ : ClosedTwo W₁)
    (lift : ∀ x b, ∃ h, D (E × F) E P.f x h = b ∧ ∀ v, D (E × F) E P.f x v = 0 →
      val W₀ x ![h,v] = 0 ∧ val W₁ x ![h,v] = 0)
    (same : ∀ x u v, D (E × F) E P.f x u = 0 → D (E × F) E P.f x v = 0 →
      val W₀ x ![u,v] = val W₁ x ![u,v]) :
    ∃! η : Subfibrations.TwoForm E N, SmoothTwo η ∧ ClosedTwo η ∧
      W₁ - W₀ = pullTwo (E × F) P.f η := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact same_connection (bundle_submersion P) hs₀ hs₁ hc₀ hc₁ lift same

end ComplexBundle

end NonlinearBKNMorphism.Coupling.Global

