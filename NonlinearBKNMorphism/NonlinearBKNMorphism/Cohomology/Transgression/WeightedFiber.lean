import NonlinearBKNMorphism.Cohomology.Transgression.CompactFiber

/-!
# Continuity of the two fiber energies in Theorem 5.32

Local identification with a fixed fiber transports the varying volume
measure to one with a continuous density. Integrating with respect to
the fixed reference measure then gives continuity in the base variable.
-/

noncomputable section
open MeasureTheory Filter Topology

namespace NonlinearBKNMorphism.Transgression

variable {S : Type*} [TopologicalSpace S]
    {X : S → Type*} [∀ s, TopologicalSpace (X s)] [∀ s, MeasurableSpace (X s)]
    {vol : (s : S) → Measure (X s)}

/-- Volume data in a local trivialization over a compact neighborhood.
Only the measure-theoretic identifications of fibers are needed, as
continuity of coefficients is checked on the trivializing product. -/
structure FiberCoordinates (vol : (s : S) → Measure (X s)) (s : S) where
  U : Set S
  neighborhood : U ∈ 𝓝 s
  compact : IsCompact U
  e : ∀ t : U, X s ≃ᵐ X t.val
  density : U → X s → NNReal
  regular : Continuous (Function.uncurry density)
  volume : ∀ t : U, MeasurePreserving (e t)
    ((vol s).withDensity (fun y => density t y)) (vol t.val)

namespace FiberCoordinates

variable [∀ s, CompactSpace (X s)] [∀ s, OpensMeasurableSpace (X s)]
    [∀ s, IsFiniteMeasureOnCompacts (vol s)]
    {s : S} (A : FiberCoordinates vol s)
    (f : (s : S) → X s → ℝ)

omit [∀ s, CompactSpace (X s)] [∀ s, IsFiniteMeasureOnCompacts (vol s)] in
/-- The chart change of variables for any measurable equivalence
carrying the reference measure times the specified density. -/
theorem change (t : A.U) :
    (∫ x, f t.val x ∂vol t.val) = ∫ y, A.density t y • f t.val (A.e t y) ∂vol s := by
  have h : Continuous (A.density t) := A.regular.comp (continuous_const.prodMk continuous_id)
  rw [← (A.volume t).integral_comp' (f t.val), integral_withDensity_eq_integral_smul h.measurable]

variable [FirstCountableTopology S] [T2Space S]

theorem integral_continuousAt
    (hf : Continuous (fun p : A.U × X s => f p.1.val (A.e p.1 p.2))) :
    ContinuousAt (fun t => ∫ x, f t x ∂vol t) s := by
  let _ : CompactSpace A.U := isCompact_iff_compactSpace.mp A.compact
  let g (t : A.U) (y : X s) := A.density t y • f t.val (A.e t y)
  have hg : Continuous (Function.uncurry g) := A.regular.smul hf
  have hi := continuous_parametric_integral_of_continuous (μ := vol s) (f := g)
    hg (isCompact_univ (X := X s))
  simp only [Measure.restrict_univ] at hi
  have hc : Continuous (fun t : A.U => ∫ x, f t.val x ∂vol t.val) :=
    hi.congr (fun t => (A.change f t).symm)
  apply ContinuousWithinAt.continuousAt _ A.neighborhood
  exact (continuousWithinAt_iff_continuousAt_domRestrict _
    (mem_of_mem_nhds A.neighborhood)).mpr hc.continuousAt

theorem integral_continuous (B : ∀ s, FiberCoordinates vol s)
    (hf : ∀ s, Continuous (fun p : (B s).U × X s => f p.1.val ((B s).e p.1 p.2))) :
    Continuous (fun t => ∫ x, f t x ∂vol t) :=
  continuous_iff_continuousAt.mpr fun s => (B s).integral_continuousAt f (hf s)

end FiberCoordinates

variable [FirstCountableTopology S] [T2Space S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [∀ s, CompactSpace (X s)] [∀ s, OpensMeasurableSpace (X s)]
    [∀ s, IsFiniteMeasureOnCompacts (vol s)] [∀ s, (vol s).IsOpenPosMeasure]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {C : (s : S) → X s → Fin n → Components E}

/-- Theorem 5.32 from local joint continuity of the trace densities
before integration. Neither continuity of the integrals nor global
coordinates on the bundle are required. -/
theorem transgressed_degree_in_charts (hn : 0 < n)
    (D : ∀ s i, RegularDirection (vol s) (fun x => C s x i))
    (h : ∀ s i x, (D s i).R x + (D s i).B x = 0)
    (A : ∀ s, FiberCoordinates vol s)
    (hp : ∀ s, Continuous (fun p : (A s).U × X s =>
      Frame.prime (C p.1.val) ((A s).e p.1 p.2)))
    (hq : ∀ s, Continuous (fun p : (A s).U × X s =>
      Frame.doublePrime (C p.1.val) ((A s).e p.1 p.2))) :
    let d := transgressedDegree (C := C) μ (fun s i => (D s i).harmonic (h s i))
    ((∀ s, Frame.Flat (C s)) → d = 0) ∧
    ((∀ s, Frame.Higgs (C s)) → 0 ≤ d ∧ ((∀ s, Frame.Flat (C s)) ↔ d = 0)) :=
  transgressed_degree_regular (C := C) hn D h
    (FiberCoordinates.integral_continuous (fun s => Frame.prime (C s)) A hp)
    (FiberCoordinates.integral_continuous (fun s => Frame.doublePrime (C s)) A hq)

end NonlinearBKNMorphism.Transgression
