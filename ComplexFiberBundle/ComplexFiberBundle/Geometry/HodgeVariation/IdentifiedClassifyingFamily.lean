import ComplexFiberBundle.Geometry.HodgeVariation.ProductFiberRestriction

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

variable {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
open Marked

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G]
    [∀ t, T2Space (V t)] [∀ t, SecondCountableTopology (V t)]

/-- On each slice the tensors in the orbit derivative are exactly
the pullbacks of the selected representatives of the original moduli
points, in every overlapping pair of smooth coordinates. -/
theorem identifiedClassifyingFamily (hg : ComplexSemisimple H e)
    (surface : Oriented D) (h : ∀ t, Principal (A t) D H) (hT : IsOpen T.region)
    (hc : Marking T D c) (hs : ChartsJoint T D c) (hol : CurveHol T c)
    (L : α → Curve (Coord T.dim) D) (hl : Realizes (T := T) L c)
    {q : ∀ t, stableClasses (A t) (c t) H e F}
    (hq : Marked.represents (D := T) (X := fun _ => S) F A c H e q) :
    ∃ (v : ∀ t, Subtype (stablePair (A t) (c t) H e F)) (fr : Marked.Frames T V α Z),
      (∀ t, Quot.mk _ (v t) = q t) ∧
      ∃ hf : Marked.familyIn (D := T) (X := fun _ => S) A c H (fun t => (v t).val) fr,
      ∀ t₀ : T.Pts, ∃ X : FrameSelection T A D H c fr t₀,
        let R := X.coordinates hg hf (fun t => (v t).property.1) hc hol
        X.SmoothAtlas hg ∧ X.RealCoordinates hg ∧
        X.Identifies R.J R.Φ (fun t => (v t).val) ∧
        Raw.PrincipalLaw R H e ∧
        HolomorphicPair (A t₀) (ℂ × Z) X.Y.U R.K R.J R.Φ ∧
        HolomorphicAction (ℂ × Z) (A t₀) H X.Y.U R.K R.J R.Φ ∧
        PrincipalHiggs (A t₀) H e X.Y.U R.Φ ∧
        ∀ b ∈ X.Y.U, ∀ w : Coord T.dim, ∃ r ψ φ,
          BundleFlow (A t₀) (orbitField R.K b w) r ψ φ ∧ SmoothIsotopy D r φ ∧
          ∀ p, ∃ i, p ∈ ((A t₀).c i).source ∧
            total R.K R.J i (b,(A t₀).c i p) (w,0) =
              (Complex.I • w,orbitField R.K b w i ((A t₀).c i p)) ∧
            ∀ a, HasDerivAt (pullPair (R.J i) (R.Φ i) b ((A t₀).c i p)
              (inChart (A t₀) ψ i) a)
              (-defect (R.J i) (R.Φ i) b ((A t₀).c i p) w a) 0 := by
  obtain ⟨v,f,hv,hf,hw⟩ := classifyingOrbitDerivative hg surface h hT hc hs hol L hl hq
  refine ⟨v,f,hv,hf,fun t₀ => ?_⟩
  obtain ⟨X,ha,hr,hd⟩ := hw t₀
  exact ⟨X,ha,hr,X.identifies hg hf (fun t => (v t).property.1) hc hol,hd⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
