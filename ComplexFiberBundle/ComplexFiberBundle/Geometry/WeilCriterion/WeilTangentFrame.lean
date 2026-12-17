import ComplexFiberBundle.Geometry.WeilCriterion.WeilRefinement
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCharacteristic

noncomputable section
open TopologicalSpace Topology Filter
open scoped Manifold
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry.Refinement
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)
variable {X B G : ComplexManifold.{0}} [Group G.carrier] {P : PrincipalGeometry X B G}
    {κ : Type} {O : κ → Opens B.carrier} (R : P.Refinement O)
    {D : κ → κ → B.carrier → ℂ →L[ℂ] ℂ} [ChartedSpace ℂ B.carrier]
    (a : MDifferentiable IC J(B) (@id B.carrier)) (b : MDifferentiable J(B) IC (@id B.carrier))
    (e : CurveFrames O D) {s : B.carrier} {i j : κ}

include a in
theorem trans_hol (i j : κ) :
    MDifferentiableOn IC J(G) (R.transition i j) (O i ∩ O j) := by
  intro s hs
  exact (((R.hol i j).mdifferentiableAt
    (((O i).isOpen.inter (O j).isOpen).mem_nhds hs)).comp s (a s)).mdifferentiableWithinAt

include b in
theorem direct_hol (hi : s ∈ O i) : MDifferentiableAt J(B) IC (e.chart i) s :=
  ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi)).comp s (b s)

include a in
theorem inverse_hol (hi : s ∈ O i) :
    MDifferentiableAt IC J(B) (e.chart i).symm (e.chart i s) :=
  (a _).comp _ ((e.invHol i).mdifferentiableAt
    ((e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi))))

include a b in
theorem dl (hi : s ∈ O i) (v : B.model) :
    mfderiv IC J(B) (e.chart i).symm (e.chart i s)
      (mfderiv J(B) IC (e.chart i) s v) = v := by
  have he : (e.chart i).symm ∘ e.chart i =ᶠ[𝓝 s] id := by
    filter_upwards [(e.chart i).open_source.mem_nhds (e.mem hi)] with _ h
    exact (e.chart i).left_inv h
  have eq := he.mfderiv_eq (I := J(B)) (I' := J(B))
  rw [mfderiv_comp s (inverse_hol a e hi) (direct_hol b e hi),mfderiv_id] at eq
  exact DFunLike.congr_fun eq v

include a b in
theorem dr (hi : s ∈ O i) (v : ℂ) :
    mfderiv J(B) IC (e.chart i) s
      (mfderiv IC J(B) (e.chart i).symm (e.chart i s) v) = v := by
  have he : e.chart i ∘ (e.chart i).symm =ᶠ[𝓝 (e.chart i s)] id := by
    filter_upwards [(e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi))]
      with _ h
    exact (e.chart i).right_inv h
  have eq := he.mfderiv_eq (I := IC) (I' := IC)
  have hd : MDifferentiableAt J(B) IC (e.chart i) ((e.chart i).symm (e.chart i s)) := by
    rw [(e.chart i).left_inv (e.mem hi)]
    exact direct_hol b e hi
  rw [mfderiv_comp _ hd (inverse_hol a e hi), (e.chart i).left_inv (e.mem hi), mfderiv_id] at eq
  exact DFunLike.congr_fun eq v

def tangent (a : MDifferentiable IC J(B) (@id B.carrier))
    (b : MDifferentiable J(B) IC (@id B.carrier))
    (hi : s ∈ O i) : B.model ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (mfderiv J(B) IC (e.chart i) s) (mfderiv IC J(B) (e.chart i).symm (e.chart i s))
    (dl a b e hi) (dr a b e hi)

include a b in
theorem tangent_overlap (hi : s ∈ O i) (hj : s ∈ O j) (v : B.model) :
    D i j s (mfderiv J(B) IC (e.chart i) s v) = mfderiv J(B) IC (e.chart j) s v := by
  have hd : MDifferentiableAt J(B) IC (e.chart j) ((e.chart i).symm (e.chart i s)) := by
    rw [(e.chart i).left_inv (e.mem hi)]
    exact direct_hol b e hj
  have h := mfderiv_comp _ hd (inverse_hol a e hi)
  rw [mfderiv_eq_fderiv, (e.chart i).left_inv (e.mem hi)] at h
  rw [e.change i j s hi hj]
  have h' := DFunLike.congr_fun h (mfderiv J(B) IC (e.chart i) s v)
  exact h'.trans (congrArg (mfderiv J(B) IC (e.chart j) s) (dl a b e hi v))

def basis (a : MDifferentiable IC J(B) (@id B.carrier))
    (b : MDifferentiable J(B) IC (@id B.carrier)) (x s : B.carrier) : B.model ≃L[ℂ] ℂ := by
  classical
  exact if h : s ∈ O (R.index x) then tangent e a b h else tangent e a b (R.contains s)

theorem basis_eq (a : MDifferentiable IC J(B) (@id B.carrier))
    (b : MDifferentiable J(B) IC (@id B.carrier)) {x : B.carrier}
    (h : s ∈ O (R.index x)) (v : B.model) :
    R.basis e a b x s v = mfderiv J(B) IC (e.chart (R.index x)) s v := by
  rw [basis,dite_eq_left h]
  rfl

def rightShift (i j : κ) (s : B.carrier) (v : ℂ) : G.model :=
  mfderiv IC J(G) (fun x => R.transition i j x * (R.transition i j s)⁻¹) s
    (mfderiv IC IC (e.chart i).symm (e.chart i s) v)

include a b in
theorem normalized_deriv (hi : s ∈ O i) (hj : s ∈ O j) (v : B.model) :
    R.rightShift e i j s (mfderiv J(B) IC (e.chart i) s v) =
      rightLogDerivative G (R.transition i j) s v := by
  let f := fun x => R.transition i j x * (R.transition i j s)⁻¹
  have hm := R.bundle.rightMultiplication_holomorphic (R.transition i j s)⁻¹
  have ht := (R.hol i j).mdifferentiableAt
    (((O i).isOpen.inter (O j).isOpen).mem_nhds (show s ∈ (O i ∩ O j : Set _) from ⟨hi,hj⟩))
  have hf : MDifferentiableAt J(B) J(G) f s := (hm _).comp s ht
  have hf' : MDifferentiableAt IC J(G) f s := hf.comp s (a s)
  have hinv := (e.invHol i).mdifferentiableAt
    ((e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi)))
  have hc : MDifferentiableAt IC J(G) f ((e.chart i).symm (e.chart i s)) := by
    rwa [(e.chart i).left_inv (e.mem hi)]
  have hb : MDifferentiableAt J(B) J(G) f ((e.chart i).symm (e.chart i s)) := by
    rwa [(e.chart i).left_inv (e.mem hi)]
  have H := (mfderiv_comp _ hc hinv).symm.trans (mfderiv_comp _ hb (inverse_hol a e hi))
  rw [(e.chart i).left_inv (e.mem hi)] at H
  have K := mfderiv_comp s (hm _) ht
  exact (DFunLike.congr_fun H (mfderiv J(B) IC (e.chart i) s v)).trans
    ((congrArg (mfderiv J(B) J(G) f s) (dl a b e hi v)).trans (DFunLike.congr_fun K v))

variable [Module (MonoidAlgebra ℂ G.carrier) G.model]

/-- Actual coordinates of the principal connection. Both tangent frames
are computed from the charts. Only the defining formula for the adjoint
representation is used. -/
def formCoordinates (a : MDifferentiable IC J(B) (@id B.carrier))
    (b : MDifferentiable J(B) IC (@id B.carrier))
    (ad : ∀ g : G.carrier, ∀ v : G.model,
      MonoidAlgebra.of ℂ G.carrier g • v = adjointTangent G g v) :
    R.bundle.FormCoordinates O R.transition D (R.rightShift e) where
  index := R.index
  contains i s hs := R.mem i s hs
  baseFrame := R.basis e a b
  lieFrame := ContinuousLinearEquiv.refl ℂ G.model
  principalTransition i j s _ _ := rfl
  baseTransition i j s hi hj v := by
    rw [R.basis_eq e a b (R.mem i s hi), R.basis_eq e a b (R.mem j s hj)]
    exact tangent_overlap a b e (R.mem i s hi) (R.mem j s hj) v
  adjoint := ad
  logDerivative i j s hi hj v := by
    rw [R.basis_eq e a b (R.mem i s hi)]
    exact R.normalized_deriv a b e (R.mem i s hi) (R.mem j s hj) v

theorem shiftLaw (a : MDifferentiable IC J(B) (@id B.carrier))
    (b : MDifferentiable J(B) IC (@id B.carrier))
    (ad : ∀ g : G.carrier, ∀ v : G.model,
      MonoidAlgebra.of ℂ G.carrier g • v = adjointTangent G g v) :
    CurveShiftLaw R.bundle (R.formCoordinates e a b ad) e :=
  fun _ _ _ _ _ _ => rfl

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry.Refinement
end
