import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterCharts
import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingInvariant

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

variable {S G E Z κ η ι α : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
    {V : B → Type*} [∀ b, TopologicalSpace (V b)]
    {A : ∀ b, Atlas (V b) E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G]
    [∀ b, T2Space (V b)] [∀ b, SecondCountableTopology (V b)]

/-- Along an arbitrary holomorphic parameter on an open complex domain
the marked comparison is computed on the original stable classes by the
actual pullback. Its real products have the invariant differentiability
property. The assumptions concerning coordinates refer to the marked
curve family on the original base, before the parameter pullback. -/
theorem marked_invariant_transport (hg : ComplexSemisimple H e) (surface : Oriented D)
    (h : ∀ b, Principal (A b) D H) (hT : IsOpen T.region)
    (hc : MarkedCoordinates N D c) (hφ : ComplexBase.Hol M N φ)
    (a : ∀ u, S ≃ₜ Y u)
    (q : T.Pts → Space F (X := Y) (V := fun u => V (φ u))
      (fun u => markedPullbackAtlas ((a u).symm) (A (φ u)))
      (fun u => markedCurveCharts ((a u).symm) (c (φ u))) H e)
    (hq : families F (X := Y) (V := fun u => V (φ u))
      (fun u => markedPullbackAtlas ((a u).symm) (A (φ u)))
      (fun u => markedCurveCharts ((a u).symm) (c (φ u))) H e M T q) :
    let k := fun t => pull F (X := fun _ => S) A c H e (φ := φ) (fun u => (a u).symm) (q t)
    let p := fun t => (k t).1
    let A' := fun t => A (p t)
    let c' := fun t => c (p t)
    (∀ t, p t = φ (q t).1 ∧ (k t).2.val =
      (markedClassEquiv (a (q t).1).symm (A (p t)) (c (p t)) H e F).symm (q t).2.val) ∧
    families F (X := fun _ => S) A c H e N T k ∧
    ∀ t₀ : T.Pts, ∃ (hm : Marking T D c') (hol : CurveHol T c')
      (v : ∀ t, Subtype (stablePair (A' t) (c' t) H e F))
      (fr : Marked.Frames T (fun t => V (p t)) α Z),
      (∀ t, Quot.mk _ (v t) = (k t).2.val) ∧
      ∃ hf : Marked.familyIn (D := T) (X := fun _ => S) A' c' H (fun t => (v t).val) fr,
      ∃ X : FrameSelection T A' D H c' fr t₀,
        let R := X.coordinates hg hf (fun t => (v t).property.1) hm hol
        X.SmoothAtlas hg ∧ X.RealCoordinates hg ∧
        X.Identifies R.J R.Φ (fun t => (v t).val) ∧
        Raw.PrincipalLaw R H e ∧
        ∃ l : CurveAtlas S (α × ℂ), Refines (centralCurve t₀ hm hol) l Prod.fst ∧
          ∃ (hj : FramedAtlas.CurveCompatible l D)
            (U' : FramedAtlas (A' t₀) l H (v t₀).val),
            U'.InvariantVariation (h (p t₀)) hg (v t₀).property.1 hj R t₀.val := by
  intro k p A' c'
  have hk : families F (X := fun _ => S) A c H e N T k :=
    pull_families F (X := fun _ => S) A c H e (fun u => (a u).symm) hφ T q hq
  refine ⟨fun _ => ⟨rfl,rfl⟩,hk,?_⟩
  intro t₀
  have hp : N.plots T p := hk.1
  have hm := MarkedCoordinates.marking hc hp
  have hj := MarkedCoordinates.joint hT hc hp
  have hol := MarkedCoordinates.curve_hol hT hc hp
  have test := MarkedCoordinates.realizes hT hc hp t₀
  obtain ⟨v,fr,hv,hf,ht⟩ := classifying_invariant (V := fun t => V (p t)) (A := A')
    (q := fun t => (k t).2.val) hg surface (fun t => h (p t)) hT hm hj hol _ test hk.2
  exact ⟨hm,hol,v,fr,hv,hf,ht t₀⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
