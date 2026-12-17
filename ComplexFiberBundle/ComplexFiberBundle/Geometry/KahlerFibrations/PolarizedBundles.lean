import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedConstruction
import ComplexFiberBundle.Geometry.KahlerFibrations.AssociatedOrbitQuotient

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open MeasureTheory
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives (kahlerVolume)
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)


open NzLean.RelativelyKahlerFibrations.Corollary427
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {S P G : ComplexManifold.{0}}
  [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [SecondCountableTopology J]
  [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier}

local notation "V₀" => Coord n
local notation "F" => fiberManifold n Y


/-- Existence of the actual associated space, quotient map,
canonical coupling and relatively holomorphic orthogonal connection
for the specified principal bundle and reduction. -/
def AssociatedCscK (A : PolarizedAction L (complexFrame G))
    (i : WeakReduction (S := S) (H := G) (P := P) π J K D R)
    (om : Forms n Y) (c : ℝ) : Prop :=
  letI := fullAction A
  ∃ (X : ComplexManifold.{0}) (Q : AssociatedQuotient π V₀ X.model Y X.carrier),
    IsQuotientMap Q.q ∧
    (∀ x : X.carrier, ∃ (p : X.carrier → P.carrier) (y : X.carrier → Y),
      ContMDiffAt 𝓘(ℂ,X.model) 𝓘(ℂ,P.model) ∞ p x ∧
      ContMDiffAt 𝓘(ℂ,X.model) 𝓘(ℂ,V₀) ∞ y x ∧ ∀ᶠ z in 𝓝 x, Q.q (p z,y z) = z) ∧
    ∃ (AK : PrincipalConnection i.bundle) (M : HamiltonianData (K := K) i.hom V₀ Y)
      (Ω₀ : RelativeKahlerOn Q),
      Represents M.form om ∧
      (∀ y : Y, ∀ a : K, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume om) = 0) ∧
      (∀ (k : J) (y : Y) (ξ : K),
        M.moment (i.hom k • y) ξ =
          M.moment y (tangentD ℝ K K (fun h : J => k⁻¹ * h * k) 1 ξ)) ∧
      HorizontalInIntersection i AK ∧
      PullsBack (Y := F) Q i AK M Ω₀.form ∧
      (∀ θ, PullsBack (Y := F) Q i AK M θ → θ = Ω₀.form) ∧
      FiberIsometries (Y := F) Q i M Ω₀.form n (fun _ => c) ∧
      (∀ (s : S.carrier) (p : P.carrier) (hp : π.proj p = s),
        letI : ChartedSpace V₀ {x : X.carrier // Q.f x = s} :=
          (frameHomeomorph (Y := F) Q p s hp).chartedSpace
        ScalarInCharts n (pullAlong V₀
          (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) Ω₀.form) (fun _ => c)) ∧
      ∃ B : ∀ x : X.carrier, TangentSequence.HorizontalLift
          (E := X.model) (B := S.model) Q.f x,
        OrthogonalLift S X Q.f Ω₀.form B ∧ RelativelyHolomorphic S X Q.f B

/-- The principal atlas and its reduction suffice. The associated
quotient with its differentiable structure is constructed here. -/
theorem associatedCscK (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (om b) x = c)
    (i : WeakReduction (S := S) (H := G) (P := P) π J K D R) (hi : Function.Injective i.hom)
    (he : ∀ g, pull (A.act g) om = om ↔ ∃ k, i.hom k = g) :
    AssociatedCscK A i om c := by
  let := fullAction A
  obtain ⟨X,Q,hq,hs⟩ :=
    associatedQuotientExists (S := S) (G := G) (P := P) π (fullActionRegular A)
  obtain ⟨AK,M,Ω₀,hm,hn,ha,hp,hunique,hfi,hsc,hb⟩ :=
    polarizedForward (S := S) (G := G) (P := P) (X := X) A (fun _ _ => rfl)
      ho hL c hc i hi he Q
  exact ⟨X,Q,hq,hs,AK,M,Ω₀,hm,hn,M.equivariant,ha,hp,hunique,hfi,hsc,hb⟩

/-- Example 4.28, forward direction. Construct the polarized group
once and apply it to every principal bundle with a reduction to the
actual metric stabilizer. -/
theorem polarizedBundles (ho : Kahler om) (hL : InChernClass L om)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (om b) x = c) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
      (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier)
      (A : PolarizedAction L (complexFrame G))
      (e : G.carrier ≃* polarizedGroup L),
        IsHomeomorph e ∧ (∀ g, A.act g = (e g).val) ∧ PolarizedGeometry A om ∧
        let K := polarizedStabilizer A om
        letI : SecondCountableTopology K := (show SecondCountableTopology ↥(K : Set G.carrier) from inferInstance)
        ∀ (S P : ComplexManifold.{0})
          (π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier)
          (V D R : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [ChartedSpace V K] [LieGroup 𝓘(ℝ,V) ∞ K]
          [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
          [TopologicalSpace R] [ChartedSpace D R] [IsManifold 𝓘(ℝ,D) ∞ R]
          (i : WeakReduction (S := S) (H := G) (P := P) π K V D R),
          i.hom = K.subtype → AssociatedCscK A i om c := by
  let := actionTopology (evalGroup (polarizedGroup L))
  obtain ⟨G,r,l,A,e,he,hg,hG⟩ := polarizedGeometry ho hL ⟨c,hc⟩
  let K := polarizedStabilizer A om
  let : SecondCountableTopology K := (show SecondCountableTopology ↥(K : Set G.carrier) from inferInstance)
  refine ⟨G,r,l,A,e,he,hg,hG,?_⟩
  dsimp only
  intro S P π V D R _ _ _ _ _ _ _ _ _ _ _ i hi
  apply associatedCscK A ho hL hc i (hi.symm ▸ K.subtype_injective)
  intro g
  rw [hi]
  exact ⟨fun h => ⟨⟨g,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.property⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
