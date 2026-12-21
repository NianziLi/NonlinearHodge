import NonlinearBKNMorphism.Geometry.FlatBundles.CompleteRiemannHilbert
import NonlinearBKNMorphism.Geometry.FlatBundles.FlatAtlasMorphisms

/-! # Realization of monodromy morphisms on the original total spaces -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory Set Filter Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

universe u
variable {X X' B Y Y' : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  {g : X'.carrier → B.carrier} {ι κ : Type u}
  {s : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
  {s' : ∀ x, TangentSequence.HorizontalLift (E := X'.model) (B := B.model) g x}
  (A : HorizontalProducts X B Y f s ι) (D : HorizontalProducts X' B Y' g s' κ)
  (h : A.atlasBundle.Hom D.atlasBundle)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IX'" => 𝓘(ℂ,X'.model)
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IP" => (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))
local notation "IQ" => (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y'.model))

/-- The original underlying map obtained from the atlas morphism. -/
def originalMap : X.carrier → X'.carrier :=
  D.originalEquiv ∘ h.toFun ∘ A.originalEquiv.symm

theorem originalMap_over (x : X.carrier) : g (originalMap A D h x) = f x := by
  change g (D.originalEquiv (h.toFun (A.originalEquiv.symm x))) = f x
  rw [D.originalEquiv_proj,h.projects]
  rfl

variable [LocallyPathConnectedSpace B.carrier]

/-- In the genuine product charts, the original map has the same local
product formula as its atlas morphism. -/
theorem originalMap_localProduct (b : B.carrier) :
    ∃ U : Set B.carrier, IsOpen U ∧ b ∈ U ∧
      U ⊆ (A.chart (A.indexAt b)).baseSet ∧ U ⊆ (D.chart (D.indexAt b)).baseSet ∧
      ∃ H : Y ⟶ Y', ∀ x : X.carrier, f x ∈ U →
        D.chart (D.indexAt b) (originalMap A D h x) =
          Prod.map id H.toFun (A.chart (A.indexAt b) x) := by
  obtain ⟨U,oU,hb,subA,subD,H,hH⟩ := h.localProduct_at A.atlasBundle D.atlasBundle b
  refine ⟨U,oU,hb,subA,subD,H,fun x hx => ?_⟩
  let z := A.originalEquiv.symm x
  have hzx : A.originalEquiv z = x := A.originalEquiv.apply_symm_apply x
  have proj : z.1 = f x := rfl
  have src := A.originalEquiv_in_chart z (A.indexAt b) (proj.symm ▸ subA hx)
  rw [hzx] at src
  change D.chart (D.indexAt b) (D.originalEquiv (h.toFun z)) = _
  rw [D.originalEquiv_in_chart _ (D.indexAt b) (by
    change (h.toFun z).1 ∈ (D.chart _).baseSet
    rw [h.projects,proj]
    exact subD hx),src]
  obtain ⟨c,y⟩ := z
  change c = f x at proj
  have hT : c ∈ U := proj.symm ▸ hx
  have h₁ : (A.core.localTriv (A.indexAt b) ⟨c,y⟩).1 = c :=
    (A.core.localTriv (A.indexAt b)).proj_toFun _
      ((A.core.localTriv (A.indexAt b)).mem_source.mpr (subA hT))
  have h₂ : (A.core.localTriv (A.indexAt b) ⟨c,y⟩).2 = A.atlasBundle.label (A.indexAt b) c y := rfl
  change (D.atlasBundle.core.localTriv (D.atlasBundle.core.indexAt b))
    (h.toFun ⟨c,y⟩) = _
  rw [hH c hT y]
  exact Prod.ext h₁.symm (congrArg H.toFun h₂.symm)

theorem originalMap_holomorphic : MDifferentiable IX IX' (originalMap A D h) := by
  intro x
  let b := f x
  let i := A.indexAt b
  let j := D.indexAt b
  let P := A.chart i
  let Q := D.chart j
  obtain ⟨U,oU,hb,subA,subD,H,eq⟩ := originalMap_localProduct A D h b
  have hP : x ∈ P.source := P.mem_source.mpr (subA hb)
  have hQ (z : X.carrier) (hz : f z ∈ U) : originalMap A D h z ∈ Q.source :=
    Q.mem_source.mpr ((originalMap_over A D h z).symm ▸ subD hz)
  let K := Prod.map (id : B.carrier → B.carrier) H.toFun
  have Kd : MDifferentiable IP IQ K :=
    mdifferentiable_fst.prodMk (H.holomorphic.comp mdifferentiable_snd)
  have du : MDifferentiableAt IX IP P x := A.forward i x hP
  have dv := D.inverse j (Q (originalMap A D h x)) (Q.toOpenPartialHomeomorph.map_source (hQ x hb))
  change MDifferentiableAt IQ IX' Q.toOpenPartialHomeomorph.symm (Q (originalMap A D h x)) at dv
  have e : Q (originalMap A D h x) = K (P x) := eq x hb
  rw [e] at dv
  apply (dv.comp x ((Kd (P x)).comp x du)).congr_of_eventuallyEq
  filter_upwards [P.continuousAt_proj hP (oU.mem_nhds hb)] with z hz
  change originalMap A D h z = Q.toOpenPartialHomeomorph.symm (K (P z))
  exact (Q.toOpenPartialHomeomorph.left_inv (hQ z hz)).symm.trans
    (congrArg Q.toOpenPartialHomeomorph.symm (eq z hz))

/-- Every morphism of the monodromy atlas is realized by a jointly
holomorphic map of the original total spaces. -/
def holomorphicOriginalMap : X ⟶ X' :=
  ⟨originalMap A D h,originalMap_holomorphic A D h⟩

/-- The realized morphism commutes with the two actual tangent splittings. -/
theorem originalMap_horizontal (x : X.carrier) (v : B.model) :
    mfderiv IX IX' (originalMap A D h) x ((s x).val v) =
      (s' (originalMap A D h x)).val v := by
  let b := f x
  let i := A.indexAt b
  let j := D.indexAt b
  let P := A.chart i
  let Q := D.chart j
  obtain ⟨U,oU,hb,subA,subD,H,eq⟩ := originalMap_localProduct A D h b
  let γ (t : B.carrier) := P.toOpenPartialHomeomorph.symm (t,(P x).2)
  let η (t : B.carrier) := Q.toOpenPartialHomeomorph.symm (t,H.toFun (P x).2)
  have px : γ b = x := P.symm_apply_mk_proj (P.mem_source.mpr (subA hb))
  have eqNear : originalMap A D h ∘ γ =ᶠ[𝓝 b] η := by
    filter_upwards [oU.mem_nhds hb] with t ht
    have hp : f (γ t) = t := P.proj_symm_apply' (subA ht)
    have ht' : f (γ t) ∈ U := hp.symm ▸ ht
    have hQ : originalMap A D h (γ t) ∈ Q.source := Q.mem_source.mpr
      ((originalMap_over A D h (γ t)).symm ▸ subD ht')
    have h₁ : P (γ t) = (t,(P x).2) := P.apply_symm_apply' (subA ht)
    have e := eq (γ t) ht'
    change Q (originalMap A D h (γ t)) = Prod.map id H.toFun (P (γ t)) at e
    rw [h₁] at e
    exact (Q.toOpenPartialHomeomorph.left_inv hQ).symm.trans
      (congrArg Q.toOpenPartialHomeomorph.symm e)
  have qx : originalMap A D h x = η b :=
    (congrArg (originalMap A D h) px).symm.trans eqNear.eq_of_nhds
  have dγ : MDifferentiableAt IB IX γ b := A.plaque_diff i (subA hb) (P x).2
  have dp : mfderiv IB IX γ b v = (s x).val v := (A.horizontal i b (subA hb) (P x).2 v).trans
    (congrArg (fun y => (s y).val v) px)
  rw [← dp,← mfderiv_comp_apply_of_eq b (originalMap_holomorphic A D h x) dγ px v,
    eqNear.mfderiv_eq,qx]
  exact D.horizontal j b (subD hb) _ v

end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
