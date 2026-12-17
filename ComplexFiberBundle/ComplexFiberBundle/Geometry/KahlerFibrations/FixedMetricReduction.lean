import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedBundles
import Batteries.Tactic.OpenPrivate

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
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {Ω : Forms n Y}
  {G S X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {f : X.carrier → S.carrier} {U : FrameAtlas (evalGroup (polarizedGroup L)) f}

local notation "Z" => Coord n

open private forgetFrames from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrameChanges
open private reducedActionRegular from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedPrincipalConverse

/-- Use the isometry corrections with a prescribed model metric. This
does not require the model metric to occur in the chosen atlas, and does
not require a choice of point of the base. -/
theorem Corrections.associated [SecondCountableTopology Y]
    (A : PolarizedAction L (complexFrame G))
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    (hc : ∃ c : ℝ, ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c)
    (h : RegularFrames ℂ S.model X.model Z U)
    {m : RelativeMetric S.model L U} (T : Corrections m Ω) :
    IsAssociated (S := S) (X := X) A m Ω := by
  classical
  let K := polarizedStabilizer A Ω
  let := fullAction A
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := realManifold S
  let : LocallyCompactSpace S.carrier := ChartedSpace.locallyCompactSpace S.model S.carrier
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ _
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : SecondCountableTopology K :=
    (show SecondCountableTopology ↥(K : Set G.carrier) from inferInstance)
  obtain ⟨hK,E,e,l,hi,hbij,_⟩ := fullStabilizerHamiltonian A ho hL hc
  have hr := forgetFrames (X := X) (S := S) h
  let V := T.atlas hr
  have hv := T.regular hr
  obtain ⟨g,hg,dg⟩ := polarizedTransitions A h
  obtain ⟨k,hk,dk⟩ := unitaryTransitions A hv hK hi
  let D : LieFrames ℂ S.model G.model G.carrier U := ⟨polarizedModel A,g,hg.1,dg⟩
  let R : LieFrames ℝ S.model E K V := ⟨unitaryModel A Ω,k,hk.1,dk⟩
  let a := fun i s => if hs : s ∈ T.V i then (⟨T.a i s,T.lift i s hs⟩ : polarizedGroup L) else 1
  have ha (i s) (hs : s ∈ V.U i) (y : Y) : U.j i s (evalGroup _ (a i s) y) = V.j i s y := by
    unfold a
    rw [dite_eq_left (show s ∈ T.V i from hs)]
    rfl
  let C : LieFrames.Change D R :=
    { hom := K.subtype
      smooth := hi
      action := fun _ _ => rfl
      sub := T.sub
      a := fun i => (polarizedModel A).symm ∘ a i
      reg := fun i s hs => mixedTransition A hr hv (i := i) (j := i) (a i)
        (fun t ht => ha i t ht.2) s ⟨T.sub i hs,hs⟩
      eqn := by
        intro i s hs y
        change U.j i s (evalGroup _ ((polarizedModel A) ((polarizedModel A).symm (a i s))) y) = _
        rw [MulEquiv.apply_symm_apply]
        exact ha i s hs y }
  have hj : Function.Injective (tangentD ℝ E G.model (fun k => C.hom k) 1) := by
    intro x y hxy
    have ht : (x,(0 : E)) = (y,0) := hbij.injective (congrArg (· +
      Complex.I • tangentD ℝ E G.model (fun k => C.hom k) 1 0) hxy)
    exact congrArg Prod.fst ht
  let i := D.reduction (X := X) (S := S) (G := G) C hj
  let Q := D.associated (X := X) (S := S) (G := G) h (fun _ _ => rfl) (fullActionRegular A)
  refine ⟨hK,D.complexTotal (X := X) (S := S) (G := G),D.principal,E,e,l,
    R.Total,inferInstance,inferInstance,inferInstance,inferInstance,R.manifold_infty,
    i,Q,rfl,C.inc_injective,rfl,D.evaluation_quotient h (fullActionRegular A),?_,?_⟩
  · intro p
    change (∃ r, C.inc r = p) ↔ IsometricFrame (S := S) (X := X) m Ω
      (D.base p) (fun y => D.ev (p,y))
    constructor
    · rintro ⟨r,rfl⟩
      apply (T.frame_iff hr (C.inc r).frame.val).mp
      rw [show (C.inc r).frame.val = r.frame.val from
        Prod.ext (C.base_inc r) (ContinuousMap.ext (C.ev_inc r))]
      exact r.frame.property
    · intro hp
      let r : R.Total := ⟨⟨p.frame.val,(T.frame_iff hr p.frame.val).mpr hp⟩⟩
      exact ⟨r,D.frame_ext (C.base_inc r) (C.ev_inc r)⟩
  · have hq : (fun w : R.Total × Y => Q.q (i.inc w.1,w.2)) = R.ev :=
      funext fun w => C.ev_inc w.1 w.2
    dsimp only
    rw [hq]
    have hd := reducedActionRegular A Ω hi
    refine ⟨R.regular_evaluation hv hd,R.evaluation_quotient hv hd,?_,?_,?_⟩
    · exact fun r y => (congrArg f (C.ev_inc r y)).trans (R.evaluation_over r y)
    · intro r y r' y'
      change D.ev (C.inc r,y) = D.ev (C.inc r',y') ↔ _
      rw [C.ev_inc,C.ev_inc]
      exact R.evaluation_orbits r y r' y'
    · intro x
      obtain ⟨r,y,dr,dy,hev⟩ := R.evaluation_sections hv x
      exact ⟨r,y,dr,dy,hev.mono fun z hz => (C.ev_inc (r z) (y z)).trans hz⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
