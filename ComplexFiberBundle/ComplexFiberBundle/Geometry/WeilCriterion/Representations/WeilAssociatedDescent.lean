import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilAssociated

/-! # Associated-bundle connection matrices and the tangent sequence -/

noncomputable section
open TopologicalSpace
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.Weil
open CoverDolbeault AdaptedFrames

universe u
variable {X S E B V ι κ G W : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [Group G] [Module (MonoidAlgebra ℂ G) W]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)
  {O : κ → Opens S} {g : κ → κ → S → G}
  {baseChange : κ → κ → S → B →L[ℂ] B} {shift : κ → κ → S → B → W}

variable {k}
namespace ActionCharts
variable (C : ActionCharts k O g baseChange shift)

/-- Product-trivialization data for recovering all holomorphic fiber fields.
Completeness concerns fields on one fixed fiber of one trivialization.
The probes are evaluations at fixed points in its model fiber. -/
structure FiberFields where
  coversChart : ∀ b x, f x ∈ O b → ∃ i, C.baseIndex i = b ∧ x ∈ U.U i
  baseSelf : ∀ b s v, baseChange b b s v = v
  shiftSelf : ∀ b s v, shift b b s v = 0
  complete : ∀ b s, s ∈ O b → ∀ t : (i : ι) → U.U i → V,
    (∀ i (x : U.U i), ∃ h : X → V, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,V) h x.val ∧
      ∃ (D : Opens X) (_ : x.val ∈ D) (l : D ≤ U.U i), ∀ y : D, h y.val = t i ⟨y.val,l y.property⟩) →
    (∀ i j x (hi : x ∈ U.U i) (hj : x ∈ U.U j), C.baseIndex i = b → C.baseIndex j = b → f x = s →
      t j ⟨x,hj⟩ = (k.totalD j ⟨x,hj⟩ ((k.totalD i ⟨x,hi⟩).symm (0,t i ⟨x,hi⟩))).2) →
    ∃ w : W, ∀ i (x : U.U i), C.baseIndex i = b → f x.val = s → C.eval i x.val w = t i x
  Probe : κ → Type u
  evaluation : ∀ b, Probe b → W →L[ℂ] V
  separate : ∀ b w, (∀ n, evaluation b n w = 0) → w = 0
  probeChart : ∀ b, Probe b → ι
  probeIndex : ∀ b n, C.baseIndex (probeChart b n) = b
  probePoint : ∀ b, Probe b → S → X
  probeSource : ∀ b n s, s ∈ O b → probePoint b n s ∈ U.U (probeChart b n)
  probeOver : ∀ b n s, s ∈ O b → f (probePoint b n s) = s
  probeHol : ∀ b n s, s ∈ O b →
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,E) (probePoint b n) s
  probeEval : ∀ b n s, s ∈ O b → C.eval (probeChart b n) (probePoint b n s) = evaluation b n

variable {C}
namespace FiberFields
variable (D : C.FiberFields)
include D

omit [FiniteDimensional ℂ B] in
private theorem eval_ext (b : κ) {w w' : W}
    (h : ∀ n, D.evaluation b n w = D.evaluation b n w') : w = w' := by
  apply sub_eq_zero.mp
  apply D.separate b
  intro n
  rw [map_sub, h, sub_self]

omit [FiniteDimensional ℂ B] in
/-- A global slope family restricts in a fixed product trivialization to a
holomorphic fiber vector field in each fixed base tangent direction. -/
theorem slope_in_fiber_space (a : k.SlopeAtlas) (b : κ) (s : S) (hs : s ∈ O b) (v : B) :
    ∃ w : W, ∀ i (x : U.U i), C.baseIndex i = b → f x.val = s →
      C.eval i x.val w = a.slope i x v := by
  apply D.complete b s hs (fun i x => a.slope i x v)
  · intro i x
    obtain ⟨h,hh,J,hx,l,he⟩ := a.hol i x
    let ev := ContinuousLinearMap.apply ℂ V v
    exact ⟨fun y => ev (h y), ev.differentiableAt.comp_mdifferentiableAt hh,
      J,hx,l, fun y => congrArg ev (he y)⟩
  · intro i j x hi hj hbi hbj _
    have h := a.overlap i j x hi hj v
    rw [C.baseBlock, hbi, hbj, D.baseSelf] at h
    rw [h, show (v,a.slope i ⟨x,hi⟩ v) = (v,0) + (0,a.slope i ⟨x,hi⟩ v) by simp,
      map_add, map_add, Prod.snd_add, C.basePartial, hbi, hbj, D.shiftSelf, map_zero, zero_add]

private def field (a : k.SlopeAtlas) (b : κ) (s : S) (hs : s ∈ O b) (v : B) : W :=
  (D.slope_in_fiber_space a b s hs v).choose

omit [FiniteDimensional ℂ B] in
private theorem eval_field (a : k.SlopeAtlas) (b : κ) (s : S) (hs : s ∈ O b) (v : B)
    (i : ι) (x : U.U i) (hb : C.baseIndex i = b) (hx : f x.val = s) :
    C.eval i x.val (D.field a b s hs v) = a.slope i x v :=
  (D.slope_in_fiber_space a b s hs v).choose_spec i x hb hx

omit [FiniteDimensional ℂ B] in
private theorem probe_field (a : k.SlopeAtlas) (b : κ) (s : S) (hs : s ∈ O b) (v : B)
    (n : D.Probe b) :
    D.evaluation b n (D.field a b s hs v) =
      a.slope (D.probeChart b n) ⟨D.probePoint b n s, D.probeSource b n s hs⟩ v := by
  rw [← D.probeEval b n s hs]
  exact D.eval_field a b s hs v _ ⟨D.probePoint b n s,D.probeSource b n s hs⟩ (D.probeIndex b n) (D.probeOver b n s hs)

private def coefficient (a : k.SlopeAtlas) (b : κ) (s : S) : B →L[ℂ] W := by
  classical
  by_cases hs : s ∈ O b
  · refine LinearMap.toContinuousLinearMap (⟨⟨D.field a b s hs, ?_⟩, ?_⟩ : B →ₗ[ℂ] W)
    · intro v w
      apply D.eval_ext b
      intro n
      simp only [map_add, D.probe_field a b s hs]
    · intro c v
      apply D.eval_ext b
      intro n
      simp only [map_smul, D.probe_field a b s hs, RingHom.id_apply]
  · exact 0

private theorem coefficient_eq (a : k.SlopeAtlas) (b : κ) (s : S) (hs : s ∈ O b) (v : B) :
    D.coefficient a b s v = D.field a b s hs v := by
  classical
  simp [coefficient, hs]

private theorem coefficient_hol [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (a : k.SlopeAtlas) (b : κ) :
    MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ,B →L[ℂ] W) (D.coefficient a b) (O b) := by
  let test (n : D.Probe b) (v : B) (φ : Module.Dual ℂ V) : Module.Dual ℂ (B →L[ℂ] W) :=
    φ.comp ((D.evaluation b n).toLinearMap.comp (ContinuousLinearMap.apply ℂ W v).toLinearMap)
  apply mdifferentiableOn_of_separating_tests (D.coefficient a b) (O b)
    (fun p : (D.Probe b × B) × Module.Dual ℂ V => test p.1.1 p.1.2 p.2)
  · intro l h
    ext v
    apply D.separate b
    intro n
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ => h ((n,v),φ)
  · rintro ⟨⟨n,v⟩,φ⟩ s hs
    let i := D.probeChart b n
    let x := D.probePoint b n s
    have hx : x ∈ U.U i := D.probeSource b n s hs
    obtain ⟨h,hh,J,hxJ,l,he⟩ := a.hol i ⟨x,hx⟩
    have hq := D.probeHol b n s hs
    let e := φ.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ V v)
    have good := e.differentiableAt.comp_mdifferentiableAt (hh.comp s hq)
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply good.congr_of_eventuallyEq
    filter_upwards [(O b).isOpen.mem_nhds hs,
      hq.continuousAt.preimage_mem_nhds (J.isOpen.mem_nhds hxJ)] with t ht hJ
    change φ (D.evaluation b n (D.coefficient a b t v)) = φ (h (D.probePoint b n t) v)
    rw [D.coefficient_eq a b t ht, D.probe_field]
    exact congrArg (fun L : B →L[ℂ] V => φ (L v)) (he ⟨_,hJ⟩).symm

private theorem coeff_overlap (a : k.SlopeAtlas) (b d : κ) (s : S)
    (hb : s ∈ O b) (hd : s ∈ O d) (v : B) :
    D.coefficient a d s (baseChange b d s v) =
      MonoidAlgebra.of ℂ G (g b d s) • D.coefficient a b s v + shift b d s v := by
  apply D.eval_ext d
  intro n
  let x := D.probePoint d n s
  let j := D.probeChart d n
  have hj : x ∈ U.U j := D.probeSource d n s hd
  have hx : f x = s := D.probeOver d n s hd
  obtain ⟨i,hbi,hi⟩ := D.coversChart b x (hx ▸ hb)
  have hbj : C.baseIndex j = d := D.probeIndex d n
  rw [← D.probeEval d n s hd]
  change C.eval j x _ = C.eval j x _
  rw [D.coefficient_eq a d s hd, D.eval_field a d s hd _ j ⟨x,hj⟩ hbj hx, map_add,
    D.coefficient_eq a b s hb]
  let w := D.field a b s hb v
  have hw : C.eval i x w = a.slope i ⟨x,hi⟩ v := D.eval_field a b s hb v i ⟨x,hi⟩ hbi hx
  have H := a.overlap i j x hi hj v
  rw [C.baseBlock, hbi, hbj, hx, ← hw,
    show (v,C.eval i x w) = (v,0) + (0,C.eval i x w) by simp, map_add, map_add, Prod.snd_add,
    C.basePartial, C.fiberPartial, hbi, hbj, hx] at H
  exact H.trans (add_comm _ _)

/-- Recover holomorphic associated forms and their affine overlap law
from the splitting by reconstructing one fiber field at a time. -/
def formsOfLift [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : k.HolomorphicLift) : ConnectionForms O g baseChange shift where
  coeff := D.coefficient (k.slopesFromLift σ)
  hol := D.coefficient_hol _
  overlap := D.coeff_overlap _

theorem globalLift_formsOfLift [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : k.HolomorphicLift) : C.globalLift (D.formsOfLift σ) = σ := by
  apply k.slopeEquivHolomorphicLift.symm.injective
  change k.slopesFromLift (C.globalLift (D.formsOfLift σ)) = k.slopesFromLift σ
  rw [C.globalLift_slopes]
  apply Atlas.SlopeAtlas.ext
  funext i x
  apply ContinuousLinearMap.ext
  intro v
  change C.eval i x.val (D.coefficient (k.slopesFromLift σ) (C.baseIndex i) (f x.val) v) = _
  rw [D.coefficient_eq _ _ _ (C.over i x)]
  exact D.eval_field _ _ _ _ _ i x rfl rfl

/-- Recovery after gluing gives the original coefficient on its chart
domain, independent of the chosen off-domain extensions. -/
theorem formsOfLift_globalLift_on [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (a : ConnectionForms O g baseChange shift) (b : κ) (s : S) (hs : s ∈ O b) :
    (D.formsOfLift (C.globalLift a)).coeff b s = a.coeff b s := by
  apply ContinuousLinearMap.ext
  intro v
  change D.coefficient (k.slopesFromLift (C.globalLift a)) b s v = _
  rw [C.globalLift_slopes, D.coefficient_eq _ b s hs]
  apply D.eval_ext b
  intro n
  rw [D.probe_field]
  change C.eval (D.probeChart b n) (D.probePoint b n s)
    (a.coeff (C.baseIndex (D.probeChart b n)) (f (D.probePoint b n s)) v) = _
  rw [D.probeEval b n s hs, D.probeIndex, D.probeOver b n s hs]

theorem hasGlobalSplitting_iff_forms [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] :
    k.holomorphicSequence.HasGlobalSplitting ↔ Nonempty (ConnectionForms O g baseChange shift) := by
  constructor
  · rintro ⟨σ,hσ⟩
    exact ⟨D.formsOfLift ⟨σ,hσ⟩⟩
  · rintro ⟨a⟩
    exact C.hasGlobalSplitting_of_forms a

end FiberFields
end ActionCharts
end NonlinearHodge.PaperGeometry.Weil
