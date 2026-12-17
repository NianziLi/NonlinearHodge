import ComplexFiberBundle.Geometry.HodgeVariation.CentralTensorsIdentity
import ComplexFiberBundle.Geometry.HodgeVariation.RechartedPrincipalVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes Marked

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
    [NormedAddCommGroup F] [NormedSpace ℂ F]

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G]
    [∀ t, T2Space (V t)] [∀ t, SecondCountableTopology (V t)]

/-- A genuine classifying family, in product coordinates whose
restrictions represent the original classes, has complex-linear
first variation in the joint deformation quotient of the central pair. -/
theorem classifying_variation (hg : ComplexSemisimple H e)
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
        ∃ l : CurveAtlas S (α × ℂ), Refines (centralCurve t₀ hc hol) l Prod.fst ∧
          ∃ (hj : FramedAtlas.CurveCompatible l D)
            (U : FramedAtlas (A t₀) l H (v t₀).val),
            U.JointVariation (h t₀) hg (v t₀).property.1 hj R t₀.val := by
  obtain ⟨v,f,hv,hf,ht⟩ := identifiedClassifyingFamily hg surface h hT hc hs hol L hl hq
  refine ⟨v,f,hv,hf,fun t₀ => ?_⟩
  obtain ⟨X,ha,hr,hi,hpair,_⟩ := ht t₀
  obtain ⟨l,he,hj,⟨U⟩⟩ := frame_refinement hc hol L hl (r := v) hf t₀
  exact ⟨X,ha,hr,hi,hpair,l,he,hj,U,U.recharted_variation (h t₀) hg (v t₀).property.1 hj _
    hpair X.Y.center_mem (X.center_eq hi)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
