import ComplexFiberBundle.Geometry.HodgeVariation.ComplexOrbitVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.IdentifiedClassifyingFamily

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes TensorJet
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

/-- Complex linearity of the parameter velocity in the quotient by
genuine infinitesimal pullbacks for every actual classifying family. -/
theorem classifyingOrbitVelocity (hg : ComplexSemisimple H e)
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
        ∃ pair : HolomorphicPair (A t₀) (ℂ × Z) X.Y.U R.K R.J R.Φ,
        HolomorphicAction (ℂ × Z) (A t₀) H X.Y.U R.K R.J R.Φ ∧
        PrincipalHiggs (A t₀) H e X.Y.U R.Φ ∧
        ∀ b, ∀ hb : b ∈ X.Y.U,
          (∀ w : Values (A t₀) Z, w ∈ LinearMap.range (orbitMap (A t₀) R.J R.Φ b) ↔
            ∃ Y r ψ φ, Field (A t₀) Y ∧ BundleFlow (A t₀) Y r ψ φ ∧ SmoothIsotopy D r φ ∧
              ∀ i (x : ((A t₀).c i).target) a, HasDerivAt
                (pullPair (R.J i) (R.Φ i) b x.val (inChart (A t₀) ψ i) a) (w i x a) 0) ∧
          (∀ z, quotientI pair hb (quotientI pair hb z) = -z) ∧
          ∀ v, classSpeed (A t₀) R.J R.Φ b (Complex.I • v) =
            quotientI pair hb (classSpeed (A t₀) R.J R.Φ b v) := by
  obtain ⟨v,f,hv,hf,hw⟩ := identifiedClassifyingFamily hg surface h hT hc hs hol L hl hq
  refine ⟨v,f,hv,hf,fun t₀ => ?_⟩
  obtain ⟨X,ha,hr,hi,hp,pair,act,basic,_⟩ := hw t₀
  refine ⟨X,ha,hr,hi,hp,pair,act,basic,fun b hb =>
    ⟨fun w => ⟨TensorJet.realizes (h t₀) pair hb w,?_⟩,
      quotientI_square pair hb,classSpeed_complex pair hb⟩⟩
  rintro ⟨_,_,_,_,hy,hflow,_,hd⟩
  exact of_flow pair hb hy hflow hd

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
