import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothPolarizedConverse
import ComplexFiberBundle.Geometry.KahlerFibrations.ClosedReductionEmbedding

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G S X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {f : X.carrier → S.carrier} {U : FrameAtlas (evalGroup (polarizedGroup L)) f}

local notation "Z" => Coord n


open MeasureTheory
open NzLean.RelativelyKahlerFibrations.Corollary427
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives (kahlerVolume)

local notation "F" => fiberManifold n Y

/-- The two principal bundles, the closed embedding of the reduction,
and the relative cscK form use the same evaluation on the original X.
Every reduced frame is isometric for both the initial family of metrics
and the constructed relative form. -/
def IsCoupled (A : PolarizedAction L (complexFrame G))
    (m : RelativeMetric S.model L U) (η : Forms n Y) (c : ℝ) : Prop :=
  let K := polarizedStabilizer A η
  letI := fullAction A
  IsCompact (K : Set G.carrier) ∧
  ∃ (P : ComplexManifold.{0})
    (π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier)
    (E : Submodule ℝ G.model) (_ : ChartedSpace E K) (_ : LieGroup 𝓘(ℝ,E) ∞ K)
    (R : Type) (_ : TopologicalSpace R) (_ : T2Space R) (_ : SecondCountableTopology R)
    (_ : ChartedSpace (S.model × E) R) (_ : IsManifold 𝓘(ℝ,S.model × E) ∞ R)
    (i : WeakReduction (S := S) (H := G) (P := P) π K E (S.model × E) R)
    (Q : AssociatedQuotient π Z X.model Y X.carrier),
    i.hom = K.subtype ∧ IsProperMap i.bundle.proj ∧ IsProperMap i.inc ∧ IsClosedEmbedding i.inc ∧
    Q.f = f ∧
    IsQuotientMap Q.q ∧
    (∀ p : P.carrier, (∃ r, i.inc r = p) ↔
      IsometricFrame (S := S) (X := X) m η (π.proj p) (fun y => Q.q (p,y))) ∧
    let q := fun w : R × Y => Q.q (i.inc w.1,w.2)
    ContMDiff ((𝓘(ℝ,S.model × E)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞ q ∧
    IsQuotientMap q ∧
    (∀ (r : R) (y : Y), f (q (r,y)) = i.bundle.proj r) ∧
    (∀ (r : R) (y : Y) (r' : R) (y' : Y), q (r,y) = q (r',y') ↔
      ∃ k : K, r' = i.bundle.act (r,k) ∧ y = k.val • y') ∧
    (∀ x : X.carrier, ∃ (r : X.carrier → R) (y : X.carrier → Y),
      ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,S.model × E) ∞ r x ∧
      ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,Z) ∞ y x ∧ ∀ᶠ z in 𝓝 x, q (r z,y z) = z) ∧
    ∃ (AK : PrincipalConnection i.bundle) (M : HamiltonianData (K := E) i.hom Z Y)
      (Ω₀ : RelativeKahlerOn Q),
      Represents M.form η ∧
      (∀ y : Y, ∀ a : E, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume η) = 0) ∧
      (∀ (k : K) (y : Y) (ξ : E),
        M.moment (i.hom k • y) ξ =
          M.moment y (tangentD ℝ E E (fun h : K => k⁻¹ * h * k) 1 ξ)) ∧
      HorizontalInIntersection i AK ∧
      PullsBack (Y := F) Q i AK M Ω₀.form ∧
      (∀ θ, PullsBack (Y := F) Q i AK M θ → θ = Ω₀.form) ∧
      FiberIsometries (Y := F) Q i M Ω₀.form n (fun _ => c) ∧
      (∀ (s : S.carrier) (p : P.carrier) (hp : π.proj p = s),
        letI : ChartedSpace Z {x : X.carrier // Q.f x = s} :=
          (frameHomeomorph (Y := F) Q p s hp).chartedSpace
        ScalarInCharts n (pullAlong Z
          (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) Ω₀.form) (fun _ => c)) ∧
      ∃ B : ∀ x : X.carrier, TangentSequence.HorizontalLift
          (E := X.model) (B := S.model) Q.f x,
        OrthogonalLift S X Q.f Ω₀.form B ∧ RelativelyHolomorphic S X Q.f B

/-- A smooth isometric reduction suffices to recover the relatively
holomorphic orthogonal connection and the unique coupling form. -/
theorem IsAssociated.coupled {A : PolarizedAction L (complexFrame G)}
    {m : RelativeMetric S.model L U} {η : Forms n Y} {c : ℝ}
    (h : IsAssociated (S := S) (X := X) A m η)
    (ho : Kahler η) (hL : InChernClass L η)
    (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (η b) x = c) :
    IsCoupled (S := S) (X := X) A m η c := by
  let K := polarizedStabilizer A η
  let := fullAction A
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ _
  let : SecondCountableTopology K := (show SecondCountableTopology ↥(K : Set G.carrier) from
    inferInstance)
  obtain ⟨hK,P,π,E,d,j,R,t,r,r',s,l,i,Q,hi,_,hf,hq,hiso,hr,hq',hb,hk,hs⟩ := h
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have inj : Function.Injective i.hom := hi.symm ▸ K.subtype_injective
  obtain ⟨hu,hv,hw⟩ := closedReductionEmbedding i inj
  have he (g : G.carrier) : pull (A.act g) η = η ↔ ∃ k, i.hom k = g := by
    rw [hi]
    exact ⟨fun h => ⟨⟨g,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.property⟩
  obtain ⟨AK,M,Ω₀,hm,hn,ha,hp,hunique,hfi,hsc,hb'⟩ :=
    polarizedForward (S := S) (G := G) (P := P) (X := X) A (fun _ _ => rfl)
      ho hL c hc i inj he Q
  exact ⟨hK,P,π,E,d,j,R,t,r,r',s,l,i,Q,hi,hu,hv,hw,hf,hq,hiso,hr,hq',hb,hk,hs,
    AK,M,Ω₀,hm,hn,M.equivariant,ha,hp,hunique,hfi,hsc,hb'⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
