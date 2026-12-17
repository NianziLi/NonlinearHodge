import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameDescent
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameChanges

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

/-- Actual holomorphic and smooth principal bundles and their quotient maps.
The orbit equivalences and local sections use the original manifold X
and the reduction consists of precisely its polarized isometric frames. -/
def IsAssociated (A : PolarizedAction L (complexFrame G))
    (m : RelativeMetric S.model L U) (η : Forms n Y) : Prop :=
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
    i.hom = K.subtype ∧ Function.Injective i.inc ∧ Q.f = f ∧
    IsQuotientMap Q.q ∧
    (∀ p : P.carrier, (∃ r, i.inc r = p) ↔
      IsometricFrame (S := S) (X := X) m η (π.proj p) (fun y => Q.q (p,y))) ∧
    let q := fun w : R × Y => Q.q (i.inc w.1,w.2)
    ContMDiff ((𝓘(ℝ,S.model × E)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,X.model) ∞ q ∧
    IsQuotientMap q ∧
    (∀ (r : R) (y : Y), f (q (r,y)) = i.bundle.proj r) ∧
    (∀ (r : R) (y : Y) (r' : R) (y' : Y), q (r,y) = q (r',y') ↔
      ∃ k : K, r' = i.bundle.act (r,k) ∧ y = k.val • y') ∧
    ∀ x : X.carrier, ∃ (r : X.carrier → R) (y : X.carrier → Y),
      ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,S.model × E) ∞ r x ∧
      ContMDiffAt 𝓘(ℝ,X.model) 𝓘(ℝ,Z) ∞ y x ∧ ∀ᶠ z in 𝓝 x, q (r z,y z) = z

omit [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] in
private theorem reducedActionRegular (A : PolarizedAction L (complexFrame G))
    (η : Forms n Y) {E : Submodule ℝ G.model} [ChartedSpace E (polarizedStabilizer A η)]
    (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ (polarizedStabilizer A η).subtype) :
    ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,Z) ∞
      (fun t : (polarizedStabilizer A η) × Y => (A.act t.1.val).e t.2) := by
  have ha : ContMDiff ((𝓘(ℝ,G.model)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,Z) ∞
      (fun t : G.carrier × Y => (A.act t.1).e t.2) := by
    intro x
    have h := fullActionRegular A x
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩
  exact ha.comp ((hi.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The reference need only be attained in one fiber of each component. -/
theorem polarizedPrincipalOnComponents
    (A : PolarizedAction L (complexFrame G))
    (h : RegularFrames ℂ S.model X.model Z U)
    (m : RelativeMetric S.model L U) (s₀ : S.carrier)
    (href : ∀ i : S.carrier, ∃ s, i ∈ connectedComponent s ∧
      Matches L (m.form s₀ s₀) (m.form s s)) :
    IsAssociated (S := S) (X := X) A m (m.form s₀ s₀) := by
  let η := m.form s₀ s₀
  let K := polarizedStabilizer A η
  let := fullAction A
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := realManifold S
  let : LocallyCompactSpace S.carrier := ChartedSpace.locallyCompactSpace S.model S.carrier
  obtain ⟨hc,E,e,l,V,D,R,C,hD,hR,hC,hinj,hv,hiso⟩ :=
    polarizedChanges (S := S) (X := X) A h m s₀ href
  have h₁ (g : G.carrier) (y : Y) : evalGroup _ (D.e g) y = g • y := by rw [hD]; rfl
  have h₂ (k : K) (y : Y) : evalGroup _ (R.e k) y = k.val • y := by rw [hR]; rfl
  have ha : ContMDiff ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z) ∞
      (fun t : G.carrier × Y => t.1 • t.2) := fullActionRegular A
  have hk : ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,Z)) 𝓘(ℝ,Z) ∞
      (fun t : K × Y => evalGroup _ (R.e t.1) t.2) := by
    simp only [h₂]
    apply reducedActionRegular A η
    rw [← hC]
    exact C.smooth
  let : SecondCountableTopology ↥(polarizedStabilizer A (m.form s₀ s₀)) :=
    (show SecondCountableTopology ↥(K : Set G.carrier) from inferInstance)
  let : SigmaCompactSpace S.carrier := inferInstance
  let i := D.reduction (X := X) (S := S) (G := G) C hinj
  let Q := D.associated (X := X) (S := S) (G := G) h h₁ ha
  refine ⟨hc,D.complexTotal (X := X) (S := S) (G := G),D.principal,E,e,l,
    R.Total,inferInstance,inferInstance,inferInstance,inferInstance,R.manifold_infty,
    i,Q,hC,C.inc_injective,rfl,D.evaluation_quotient h ?_,hiso,?_⟩
  · simp only [h₁]
    exact ha
  · have he : (fun w : R.Total × Y => Q.q (i.inc w.1,w.2)) = R.ev :=
      funext fun w => C.ev_inc w.1 w.2
    dsimp only
    have he' (r : R.Total) (y : Y) : Q.q (i.inc r,y) = R.ev (r,y) := C.ev_inc r y
    rw [he]
    simp only [he']
    refine ⟨R.regular_evaluation hv hk,R.evaluation_quotient hv hk,
      R.evaluation_over,?_,R.evaluation_sections hv⟩
    intro r y r' y'
    rw [R.evaluation_orbits]
    simp only [h₂]
    rfl

/-- Example 4.28, line 1810. Starting with holomorphic polarized products
and a smooth cscK family, choose the model metric on any one fiber. -/
theorem polarizedPrincipalConverse [PreconnectedSpace S.carrier]
    (A : PolarizedAction L (complexFrame G))
    (h : RegularFrames ℂ S.model X.model Z U)
    (m : RelativeMetric S.model L U) (s₀ : S.carrier) :
    IsAssociated (S := S) (X := X) A m (m.form s₀ s₀) := by
  apply polarizedPrincipalOnComponents (S := S) (X := X) A h m s₀
  intro i
  exact ⟨s₀,by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,Matches.refl _ _⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
