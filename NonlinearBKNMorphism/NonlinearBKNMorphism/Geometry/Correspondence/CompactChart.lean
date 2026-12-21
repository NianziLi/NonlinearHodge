import NonlinearBKNMorphism.Geometry.Correspondence.CompactFlow
import NonlinearBKNMorphism.Geometry.Correspondence.ActionAverage

/-!
# The local chart action of a compact group

The group parameter is only assumed continuous in matrix coordinates.
Local logarithms lift it to a holomorphic family. The partial derivative
in the fiber variable is then continuous in both arguments.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set
open scoped Manifold Topology

universe u

private theorem partial_continuous {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a : E × F → E} {z : E × F} (ha : AnalyticAt ℂ a z) :
    ContinuousAt (fun w : E × F => fderiv ℂ (fun x => a (x, w.2)) w.1) z := by
  apply (ha.fderiv.continuousAt.clm_comp
    (continuousAt_const (y := ContinuousLinearMap.inl ℂ E F))).congr_of_eventuallyEq
  filter_upwards [ha.eventually_analyticAt] with w hw
  exact (hw.differentiableAt.hasFDerivAt.comp w.1 (hasFDerivAt_prodMk_left w.1 w.2)).fderiv

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) (p : L.Y.carrier)

local notation "e" => chartAt L.Y.model p

/-- Coordinate action on the intersection of chart domains. -/
def chartAct (g : L.G.Points) (x : L.Y.model) := e (L.act g ((e).symm x))

private theorem param_orbit (g : L.G.Points) :
    MDifferentiableOn 𝓘(ℂ, L.Y.model × L.G.Lie) 𝓘(ℂ,L.Y.model)
      (fun z => L.act (L.G.param g z.2) ((e).symm z.1)) (Prod.fst ⁻¹' (e).target) := by
  have hp : Differentiable ℂ
      (L.G.coord ∘ (fun z : L.Y.model × L.G.Lie => L.G.param g z.2)) :=
    (L.G.param_diff g).comp differentiable_snd
  apply L.act_on_parameters ((e).open_target.preimage continuous_fst) hp.differentiableOn
    (y := fun z => (e).symm z.1)
  intro z hz
  have h : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (e).symm z.1 :=
    (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) p).symm.mdifferentiableAt hz
  exact (h.comp z (mdifferentiableAt_iff_differentiableAt.mpr
    differentiable_fst.differentiableAt)).mdifferentiableWithinAt

private theorem param_chart_analytic (g : L.G.Points) (x : L.Y.model) (u : L.G.Lie)
    (hx : x ∈ (e).target) (hy : L.act (L.G.param g u) ((e).symm x) ∈ (e).source) :
    AnalyticAt ℂ (fun z : L.Y.model × L.G.Lie => chartAct L p (L.G.param g z.2) z.1)
      (x, u) := by
  let _ := FiniteDimensional.completeSpace ℂ L.Y.model
  let a (z : L.Y.model × L.G.Lie) := L.act (L.G.param g z.2) ((e).symm z.1)
  let U : Set (L.Y.model × L.G.Lie) := Prod.fst ⁻¹' (e).target
  have ho : IsOpen U := (e).open_target.preimage continuous_fst
  have ha : MDifferentiableOn 𝓘(ℂ,L.Y.model × L.G.Lie) 𝓘(ℂ,L.Y.model) a U :=
    param_orbit L p g
  have hd : DifferentiableOn ℂ (e ∘ a) (U ∩ a ⁻¹' (e).source) := by
    intro z hz
    have he : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) e (a z) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) p).mdifferentiableAt hz.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (he.comp z (ha.mdifferentiableAt (ho.mem_nhds hz.1)))).differentiableWithinAt
  exact MultiComplexRegularity.differentiableOn_analyticOnNhd
    (ha.continuousOn.isOpen_inter_preimage ho (e).open_source) hd (x, u) ⟨hx,hy⟩

variable {A : Type*} [TopologicalSpace A] (g : A → L.G.Points)

set_option maxHeartbeats 600000 in
theorem chart_joint (hg : Continuous (L.G.coord ∘ g)) (x : L.Y.model) (k : A)
    (hx : x ∈ (e).target) :
    ContinuousAt (fun z : L.Y.model × A => L.act (g z.2) ((e).symm z.1)) (x, k) ∧
    (L.act (g k) ((e).symm x) ∈ (e).source →
      ContinuousAt (fun z : L.Y.model × A => chartAct L p (g z.2) z.1) (x, k) ∧
      DifferentiableAt ℂ (chartAct L p (g k)) x ∧
      ContinuousAt (fun z : L.Y.model × A => fderiv ℂ (chartAct L p (g z.2)) z.1) (x, k)) := by
  let _ := FiniteDimensional.completeSpace ℂ L.Y.model
  obtain ⟨u, hu, he⟩ := L.G.local_parameter g (x := k) hg.continuousAt
  have h : ContinuousAt (fun z : L.Y.model × A => (z.1, u z.2)) (x, k) :=
    continuousAt_fst.prodMk (hu.comp continuousAt_snd)
  have hne : ∀ᶠ z : L.Y.model × A in 𝓝 (x,k), L.G.param (g k) (u z.2) = g z.2 :=
    (continuousAt_snd (p := (x,k))).eventually he
  have h₁ : ContinuousAt (fun z : L.Y.model × A => L.act (g z.2) ((e).symm z.1)) (x,k) := by
    have ho : IsOpen ((Prod.fst : L.Y.model × L.G.Lie → _) ⁻¹' (e).target) :=
      (e).open_target.preimage continuous_fst
    apply (((param_orbit L p (g k)).mdifferentiableAt
      (ho.mem_nhds (show (x,u k) ∈ _ from hx))).continuousAt.comp (f := fun z : L.Y.model × A => (z.1, u z.2)) h).congr_of_eventuallyEq
    filter_upwards [hne] with z hz
    exact congrArg (fun a => L.act a ((e).symm z.1)) hz.symm
  refine ⟨h₁, fun hy => ⟨((e).continuousAt hy).comp (f := fun z : L.Y.model × A => L.act (g z.2) ((e).symm z.1)) h₁, ?_, ?_⟩⟩
  · have h₂ : MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (L.act (g k)) :=
      (show ComplexManifold.HolomorphicMap L.Y L.Y from (L.action (g k)).asIso.hom).holomorphic
    have h₃ := (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) p).symm.mdifferentiableAt hx
    have h₄ := (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) p).mdifferentiableAt hy
    exact mdifferentiableAt_iff_differentiableAt.mp (h₄.comp x ((h₂ _).comp x h₃))
  · have h₂ : L.act (L.G.param (g k) (u k)) ((e).symm x) ∈ (e).source := by
      rw [show L.G.param (g k) (u k) = g k from he.self_of_nhds]
      exact hy
    apply ((partial_continuous (param_chart_analytic L p (g k) x (u k) hx h₂)).comp
      (f := fun z : L.Y.model × A => (z.1, u z.2)) h
      ).congr_of_eventuallyEq
    filter_upwards [hne] with z hz
    exact congrArg (fun a => fderiv ℂ (chartAct L p a) z.1) hz.symm

variable (v : L.G.Lie)

local notation "C" => (L.G.flowClosure v : Type)

/-- A single neighbourhood for all translates. No choice of a chart
invariant under the entire group is needed. -/
private theorem compact_patch [CompactSpace C] (x₀ : L.Y.model)
    (hx : x₀ ∈ (e).target) (hz : field L v p x₀ = 0) :
    ∃ U : Set L.Y.model, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (e).target ∧
      ∀ x ∈ U, ∀ k : C, L.act k.val ((e).symm x) ∈ (e).source := by
  let T := ((e).target : Set L.Y.model) ×ˢ (univ : Set C)
  let a (z : L.Y.model × C) := L.act z.2.val ((e).symm z.1)
  have hg : Continuous (L.G.coord ∘ (fun k : C => k.val)) :=
    L.G.embedding.continuous.comp continuous_subtype_val
  have ha : ContinuousOn a T := by
    rintro ⟨x,k⟩ h
    exact (chart_joint L p _ hg x k h.1).1.continuousWithinAt
  have ho : IsOpen (T ∩ a ⁻¹' (e).source) :=
    ha.isOpen_inter_preimage ((e).open_target.prod isOpen_univ) (e).open_source
  have hb : ({x₀} : Set L.Y.model) ×ˢ (univ : Set C) ⊆ T ∩ a ⁻¹' (e).source := by
    rintro ⟨x,k⟩ ⟨h, _⟩
    have hx' : x = x₀ := h
    subst x₀
    refine ⟨⟨hx, mem_univ _⟩, ?_⟩
    change L.act k.val ((e).symm x) ∈ (e).source
    rw [flowClosure_fixed L v p _ ((e).map_target hx) (by rw [(e).right_inv hx]; exact hz)]
    exact (e).map_target hx
  obtain ⟨U, V, hU, _, h₀, hV, hsub⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ ho hb
  refine ⟨U, hU, h₀ (mem_singleton _), fun x hx' => ?_, fun x hx' k => ?_⟩
  · exact (hsub (show (x, (1 : C)) ∈ U ×ˢ V from ⟨hx', hV (mem_univ _)⟩)).1.1
  · exact (hsub (show (x, k) ∈ U ×ˢ V from ⟨hx', hV (mem_univ _)⟩)).2

/-- At a zero of a real generator the compact orbit closure acts
in the chosen chart by a holomorphic family with continuous derivative. -/
theorem compact_chart_action [CompactSpace C] (x₀ : L.Y.model)
    (hx : x₀ ∈ (e).target) (hz : field L v p x₀ = 0) :
    ∃ U ⊆ (e).target, ∃ a : LocalHolAction C x₀ U,
      a.act = (fun k => chartAct L p k.val) ∧
      ∀ x ∈ U, ∀ k : C, L.act k.val ((e).symm x) ∈ (e).source := by
  obtain ⟨U, ho, h₀, hs, hu⟩ := compact_patch L p v x₀ hx hz
  have hg : Continuous (L.G.coord ∘ (fun k : C => k.val)) :=
    L.G.embedding.continuous.comp continuous_subtype_val
  refine ⟨U, hs, {
    act := fun k => chartAct L p k.val
    isOpen := ho
    mem := h₀
    fix := ?_
    one := ?_
    mul := ?_
    cont := ?_
    hol := ?_
    deriv := ?_ }, rfl, hu⟩
  · intro k
    unfold chartAct
    rw [flowClosure_fixed L v p _ ((e).map_target hx) (by rw [(e).right_inv hx]; exact hz)]
    exact (e).right_inv hx
  · intro x hx'
    have h : L.act 1 = id := by rw [ReductiveOfKahlerType.act, map_one]; rfl
    change e (L.act 1 ((e).symm x)) = x
    rw [h, id_eq, (e).right_inv (hs hx')]
  · intro g h x hx'
    simp only [chartAct, (e).left_inv (hu x hx' h)]
    have m (a b : L.G.Points) : L.act (a * b) = L.act a ∘ L.act b := by
      rw [ReductiveOfKahlerType.act, map_mul]
      rfl
    exact congrArg (fun b => e (b ((e).symm x))) (m g.val h.val).symm
  · rintro ⟨x,k⟩ h
    exact ((chart_joint L p _ hg x k (hs h.1)).2 (hu x h.1 k)).1.continuousWithinAt
  · intro k x h
    exact ((chart_joint L p _ hg x k (hs h)).2 (hu x h k)).2.1.differentiableWithinAt
  · rintro ⟨x,k⟩ h
    exact ((chart_joint L p _ hg x k (hs h.1)).2 (hu x h.1 k)).2.2.continuousWithinAt

end NonlinearBKNMorphism.ProjectiveMonodromy
