import ComplexFiberBundle.Geometry.HodgeVariation.MarkedTypeComparison

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (δ : Model.Index.{u,v,w} D hg)

local notation "F₀" => (ℂ × Z)

variable (O : FiniteSlices (ambient hg c δ))

abbrev objectsAt (b : B) :=
  Fiber F₀ (Model.representative δ).A (c b) H e

abbrev classesAt (b : B) : Plots (objectsAt hg c δ b) :=
  Marked.fixed F₀ (Model.representative δ).A (c b) H e

abbrev labelsAt (b : B) : Plots (objectsAt hg c δ b) :=
  inducedPlots O.maps (Sigma.mk b : objectsAt hg c δ b → ambient hg c δ)

def coveredAt (b : B) : Set (objectsAt hg c δ b) :=
  {v | ∃ i z, O.w i z = ⟨b,v⟩}

/-- Identify the fixed fiber with its stable moduli space, on the
open subset covered by the chosen uniformizers. -/
structure FixedCurveCharts : Prop where
  op : ∀ b, PlotOpen (classesAt hg c δ b) (coveredAt hg c δ O b)
  plots : ∀ (b : B) (T : Parameter) (a : T.Pts → objectsAt hg c δ b),
    (∀ t, a t ∈ coveredAt hg c δ O b) →
      (Saturated (classesAt hg c δ b) T a ↔ Saturated (labelsAt hg c δ O b) T a)

omit [TopologicalSpace B] in
theorem fixed_regular (h : FixedCurveCharts hg c δ O)
    (b : B) {z : objectsAt hg c δ b} (hz : z ∈ coveredAt hg c δ O b) :
    Good F₀ (Model.representative δ).A (c b) H e z ↔
    RegularPoint (Saturated (labelsAt hg c δ O b)) z := by
  rw [good_iff]
  let V := coveredAt hg c δ O b
  let r := classesAt hg c δ b
  let s := labelsAt hg c δ O b
  let i := (Subtype.val : V → objectsAt hg c δ b)
  have he : inducedPlots (Saturated r) i = inducedPlots (Saturated s) i := by
    funext T a
    exact propext (h.plots b T (i ∘ a) fun t => (a t).property)
  have hr : PlotOpen (Saturated r) V := fun _ _ hq => saturated_preimage_open (h.op b) hq
  have hs : PlotOpen s V := by
    rintro T a ⟨j,k,_,hk⟩
    have eq : a ⁻¹' V = univ := Set.eq_univ_of_forall fun t =>
      ⟨j,k t,(congrFun hk t).symm⟩
    rw [eq]
    exact isOpen_univ
  have hss : PlotOpen (Saturated s) V := fun _ _ hq => saturated_preimage_open hs hq
  let x : V := ⟨z,hz⟩
  constructor
  · intro h₀
    have hl := RegularPoint.restrict hr x h₀
    change RegularPoint (inducedPlots (Saturated r) i) x at hl
    rw [he] at hl
    exact RegularPoint.of_open (Descent.stable s) hss x hl
  · intro h₀
    have hl := RegularPoint.restrict hss x h₀
    change RegularPoint (inducedPlots (Saturated s) i) x at hl
    rw [← he] at hl
    exact RegularPoint.of_open (Descent.stable r) hr x hl

omit [TopologicalSpace B] in
theorem fixed_marked (h : FixedCurveCharts hg c δ O)
    (hc : ∀ z, ∃ i, O.label i 0 = forget hg c δ z)
    (b : B) (T : Parameter) (v : T.Pts → atTarget hg c δ b)
    (hv : markedFiber hg c δ b T v) :
    marked hg c δ O T (fun t => ⟨b,v t⟩) := by
  have hz : ∀ t, (v t).val ∈ coveredAt hg c δ O b := by
    intro t
    obtain ⟨i,hi⟩ := hc ⟨b,v t⟩
    exact ⟨i,O.center i,hi⟩
  have hl : ChartPlot (classesAt hg c δ b) T (fun t => (v t).val) := hv
  have hs := (h.plots b T (fun t => (v t).val) hz).mp hl.saturated
  exact hs.mapWith (s := O.maps) (fun _ => Sigma.mk b) (fun _ _ _ _ hq => hq)

omit [TopologicalSpace B] in
theorem object_inj (b : B) : Function.Injective
    (Sigma.mk b : objectsAt hg c δ b → ambient hg c δ) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

omit [TopologicalSpace B] in
theorem object_range (b : B) (x : ambient hg c δ) :
    x ∈ range (Sigma.mk b : objectsAt hg c δ b → ambient hg c δ) ↔ x.1 = b := by
  rcases x with ⟨a,x⟩
  constructor
  · rintro ⟨v,h⟩
    exact (congrArg Sigma.fst h).symm
  · intro he
    change a = b at he
    subst a
    exact ⟨x,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
