import NonlinearBKNMorphism.Analysis.ODE.ComplexFlowVariation

/-! # Successive horizontal flows of commuting holomorphic vector fields -/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype ι] {X : ι → E → E} {U : ι → Set E} {W : Set E}
  (F : ∀ i, AutonomousFlow (X i) (U i) W)

/-- Compose the indexed local flows, applying the head of the list last. -/
def composeFlows : List ι → ((ι → ℂ) × E) → E
  | [] => Prod.snd
  | i :: l => fun q => (F i).value (q.1 i, composeFlows l q)

/-- Domain on which every intermediate flow in the composition is defined. -/
def flowDomain : List ι → Set ((ι → ℂ) × E)
  | [] => Prod.snd ⁻¹' W
  | i :: l => flowDomain l ∩ (fun q => (q.1 i, composeFlows F l q)) ⁻¹' (ball 0 (F i).radius ×ˢ U i)

private def timeCoordinate (i : ι) : ((ι → ℂ) × E) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) E)

omit [FiniteDimensional ℂ E] in
/-- On its natural open domain the composite is holomorphic and remains
in the common neighborhood of the vector fields. -/
theorem composeFlows_regular (oU : ∀ i, IsOpen (U i)) (oW : IsOpen W) (l : List ι) :
    IsOpen (flowDomain F l) ∧ DifferentiableOn ℂ (composeFlows F l) (flowDomain F l) ∧
      MapsTo (composeFlows F l) (flowDomain F l) W := by
  induction l with
  | nil => exact ⟨oW.preimage continuous_snd,differentiableOn_snd,fun _ h => h⟩
  | cons i l ih =>
    let step (q : (ι → ℂ) × E) := (q.1 i, composeFlows F l q)
    have stepDiff : DifferentiableOn ℂ step (flowDomain F l) :=
      (timeCoordinate (E := E) i).differentiableOn.prodMk ih.2.1
    have sub : flowDomain F (i :: l) ⊆ flowDomain F l := inter_subset_left
    have stepMaps : MapsTo step (flowDomain F (i :: l)) (ball 0 (F i).radius ×ˢ U i) :=
      fun _ h => h.2
    refine ⟨stepDiff.continuousOn.isOpen_inter_preimage ih.1 (isOpen_ball.prod (oU i)),
      (F i).holomorphic.comp (stepDiff.mono sub) stepMaps, ?_⟩
    intro q hq
    exact (F i).inside _ _ (stepMaps hq).1 (stepMaps hq).2

omit [FiniteDimensional ℂ E] [Fintype ι] in
/-- At zero time the composite exists and equals the given initial point. -/
theorem composeFlows_at_zero (l : List ι) {x : E} (hx : x ∈ W)
    (hU : ∀ i ∈ l, x ∈ U i) :
    ((0 : ι → ℂ), x) ∈ flowDomain F l ∧ composeFlows F l (0, x) = x := by
  induction l with
  | nil => exact ⟨hx,rfl⟩
  | cons i l ih =>
    have h := ih (fun j hj => hU j (List.mem_cons_of_mem _ hj))
    have hi := hU i List.mem_cons_self
    refine ⟨⟨h.1,mem_ball_self (F i).radius_pos, ?_⟩, ?_⟩
    · change composeFlows F l (0, x) ∈ U i
      rw [h.2]
      exact hi
    · change (F i).value (0, composeFlows F l (0, x)) = x
      rw [h.2, (F i).initial x hi]

omit [FiniteDimensional ℂ E] [Fintype ι] in
private theorem AutonomousFlow.directional {i : ι} (oU : IsOpen (U i)) {q : ℂ × E}
    (hq : q ∈ ball 0 (F i).radius ×ˢ U i) (a : ℂ) (v : E) :
    fderiv ℂ (F i).value q (a,v) =
      a • X i ((F i).value q) + fderiv ℂ (F i).value q (0,v) := by
  have split : ((a, 0) + (0, v) : ℂ × E) = (a, v) := by simp
  have scale : a • ((1, 0) : ℂ × E) = (a, 0) := by simp [smul_eq_mul]
  rw [← split, map_add, ← scale, map_smul]
  exact congrArg (fun x : E => a • x + fderiv ℂ (F i).value q (0,v))
    ((F i).time_derivative oU hq.1 hq.2)

/-- Differentiating in the time coordinates gives the corresponding sum
of horizontal vector fields when the fields commute. -/
theorem composeFlows_fderiv_time (oU : ∀ i, IsOpen (U i)) (oW : IsOpen W)
    (hol : ∀ i, DifferentiableOn ℂ (X i) W)
    (bracket : ∀ i j x, x ∈ W → fderiv ℂ (X j) x (X i x) = fderiv ℂ (X i) x (X j x))
    (l : List ι) {q : (ι → ℂ) × E} (hq : q ∈ flowDomain F l) (w : ι → ℂ) :
    fderiv ℂ (composeFlows F l) q (w, 0) =
      (l.map fun i => w i • X i (composeFlows F l q)).sum := by
  induction l with
  | nil =>
    change fderiv ℂ (Prod.snd : ((ι → ℂ) × E) → E) q (w, 0) = 0
    rw [fderiv_snd]
    rfl
  | cons i l ih =>
    let step (q : (ι → ℂ) × E) := (q.1 i, composeFlows F l q)
    obtain ⟨oD, hd, _⟩ := composeFlows_regular F oU oW l
    have dTail := hd.differentiableAt (oD.mem_nhds hq.1)
    have ds : DifferentiableAt ℂ step q :=
      (timeCoordinate (E := E) i).differentiableAt.prodMk dTail
    have hstep : step q ∈ ball 0 (F i).radius ×ˢ U i := hq.2
    have df := (F i).holomorphic.differentiableAt ((isOpen_ball.prod (oU i)).mem_nhds hstep)
    have dstep : fderiv ℂ step q (w, 0) = (w i, fderiv ℂ (composeFlows F l) q (w, 0)) := by
      change fderiv ℂ (fun q => ((timeCoordinate (E := E) i) q, composeFlows F l q)) q (w, 0) = _
      rw [(timeCoordinate (E := E) i).differentiableAt.fderiv_prodMk dTail,
        (timeCoordinate (E := E) i).fderiv]
      rfl
    have push (j : ι) :
        fderiv ℂ (F i).value (step q) (0, X j (composeFlows F l q)) =
          X j (composeFlows F (i :: l) q) :=
      (F i).preserves_bracketZero (oU i) oW (hol i) (hol j) (bracket i j) hstep.2 hstep.1
    let T := (fderiv ℂ (F i).value (step q)).comp (ContinuousLinearMap.inr ℂ ℂ E)
    have transform :
        T ((l.map fun j => w j • X j (composeFlows F l q)).sum) =
          (l.map fun j => w j • X j (composeFlows F (i :: l) q)).sum := by
      rw [map_list_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      change T (w j • X j (composeFlows F l q)) = _
      rw [map_smul]
      exact congrArg (fun v : E => w j • v) (push j)
    change fderiv ℂ ((F i).value ∘ step) q (w, 0) =
      w i • X i (composeFlows F (i :: l) q) + (l.map fun j => w j • X j (composeFlows F (i :: l) q)).sum
    rw [fderiv_comp q df ds]
    change fderiv ℂ (F i).value (step q) (fderiv ℂ step q (w, 0)) = _
    rw [dstep, AutonomousFlow.directional F (i := i) (oU i) hstep, ih hq.1]
    exact congrArg (fun v : E => w i • X i (composeFlows F (i :: l) q) + v) transform


omit [FiniteDimensional ℂ E] [Fintype ι] in
/-- Under a linear projection on which the vector field is constant,
the flow projects to the corresponding straight line. -/
theorem AutonomousFlow.linearProjection {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Y : E → E} {U₀ W₀ : Set E} (H : AutonomousFlow Y U₀ W₀)
    (P : E →L[ℂ] B) (a : B) (project : ∀ y ∈ W₀, P (Y y) = a)
    {t : ℂ} {x : E} (ht : t ∈ ball 0 H.radius) (hx : x ∈ U₀) :
    P (H.value (t,x)) = P x + t • a := by
  have f (z : ℂ) (hz : z ∈ ball 0 H.radius) :
      HasDerivAt (fun s => P (H.value (s,x))) a z := by
    have d := P.hasFDerivAt.comp_hasDerivAt z (H.equation z x hz hx)
    rwa [project _ (H.inside z x hz hx)] at d
  have g (z : ℂ) : HasDerivAt (fun s : ℂ => P x + s • a) a z := by
    simpa using ((hasDerivAt_id z).smul_const a).const_add (P x)
  have ini : P (H.value (0,x)) = P x + (0 : ℂ) • a := by rw [H.initial x hx, zero_smul, add_zero]
  exact unique_on_disk (V := fun _ _ => a) (K := 0) (S := univ)
    (fun _ _ => (LipschitzWith.const a).lipschitzOnWith) f (fun z _ => g z)
    (mapsTo_univ _ _) (mapsTo_univ _ _) ini ht

omit [FiniteDimensional ℂ E] [Fintype ι] in
theorem composeFlows_linearProjection {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : E →L[ℂ] B) (a : ι → B) (project : ∀ i y, y ∈ W → P (X i y) = a i)
    (l : List ι) {q : (ι → ℂ) × E} (hq : q ∈ flowDomain F l) :
    P (composeFlows F l q) = P q.2 + (l.map fun i => q.1 i • a i).sum := by
  induction l with
  | nil => simp [composeFlows]
  | cons i l ih =>
    change P ((F i).value (q.1 i, composeFlows F l q)) =
      P q.2 + (q.1 i • a i + (l.map fun j => q.1 j • a j).sum)
    rw [(F i).linearProjection P (a i) (project i) hq.2.1 hq.2.2, ih hq.1]
    abel

omit [FiniteDimensional ℂ E] [Fintype ι] in
/-- With all time coordinates zero, membership in the composition domain
implies that the composite fixes its initial value. -/
theorem composeFlows_eq_of_zero (l : List ι) {x : E}
    (h : ((0 : ι → ℂ), x) ∈ flowDomain F l) :
    composeFlows F l (0,x) = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hv : composeFlows F l (0,x) ∈ U i := h.2.2
    change (F i).value (0,composeFlows F l (0,x)) = x
    exact ((F i).initial _ hv).trans (ih h.1)

end NonlinearHodge.PaperGeometry.ComplexODE
