import ComplexFiberBundle.Geometry.FlatBundles.FlatPrincipalDeckDescent
import Mathlib.GroupTheory.PresentedGroup
import ComplexFiberBundle.Topology.Surfaces.PolygonEdgePresentation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Li and Sheng, proof of Lemma 3.23. Once a surface presentation exists
with an unspecified number of handles, the project's period-space
convention fixes the number of handles uniquely.
-/
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
noncomputable section

open Filter
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open NzLean.HolomorphicConnections.PolygonEdgePresentation

abbrev WordGroup (g : ℕ) := PresentedGroup ({relator g} : Set _)

variable {Γ : Type} [Group Γ] {g : ℕ}

private def periodCharacter (e : Γ ≃* WordGroup g) (f : periodSpace Γ) :
    WordGroup g →* Multiplicative ℂ where
  toFun x := Multiplicative.ofAdd (f.val (e.symm x))
  map_one' := by
    have h := f.property 1 1
    rw [one_mul] at h
    rw [map_one]
    have hh : f.val 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    exact congrArg Multiplicative.ofAdd hh
  map_mul' x y := by
    rw [map_mul]
    exact congrArg Multiplicative.ofAdd (f.property _ _)

private theorem killWord (v : Fin g × Bool → Multiplicative ℂ) (l : List (Fin g)) :
    FreeGroup.lift v (relOn l) = 1 := by
  induction l with
  | nil => exact map_one _
  | cons i l ih =>
    rw [relOn, map_mul, ih, mul_one, commWord, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp only [FreeGroup.lift_apply_of]
    rw [mul_right_comm (v (i,false)) (v (i,true)), mul_inv_cancel, one_mul, mul_inv_cancel]

private def evaluatePeriod (e : Γ ≃* WordGroup g) :
    periodSpace Γ →ₗ[ℂ] (Fin g × Bool → ℂ) where
  toFun f i := f.val (e.symm (PresentedGroup.of i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surfacePeriodCoordinates (e : Γ ≃* WordGroup g) :
    ∃ F : periodSpace Γ ≃ₗ[ℂ] (Fin g × Bool → ℂ),
      ∀ f i, F f i = f.val (e.symm (PresentedGroup.of i)) := by
  have hi : Function.Injective (evaluatePeriod e) := by
    intro f h heq
    have he : periodCharacter e f = periodCharacter e h := by
      apply PresentedGroup.ext
      intro i
      exact congrArg Multiplicative.ofAdd (congrFun heq i)
    apply Subtype.ext
    funext z
    have ht := congrArg Multiplicative.toAdd (DFunLike.congr_fun he (e z))
    change f.val (e.symm (e z)) = h.val (e.symm (e z)) at ht
    rwa [e.symm_apply_apply] at ht
  have hs : Function.Surjective (evaluatePeriod e) := by
    intro v
    let w := Multiplicative.ofAdd ∘ v
    have hk : ∀ r ∈ ({relator g} : Set _), FreeGroup.lift w r = 1 := by
      intro r hr
      rw [show r = relator g from hr, relator]
      exact killWord _ _
    let f := PresentedGroup.toGroup hk
    let u : periodSpace Γ := ⟨fun z => Multiplicative.toAdd (f (e z)),by
      intro a b
      dsimp only
      rw [map_mul,map_mul]
      rfl⟩
    refine ⟨u,funext fun i => ?_⟩
    change Multiplicative.toAdd (f (e (e.symm (PresentedGroup.of i)))) = v i
    rw [e.apply_symm_apply, show f (PresentedGroup.of i) = w i from PresentedGroup.toGroup.of hk]
    rfl
  exact ⟨LinearEquiv.ofBijective (evaluatePeriod e) ⟨hi,hs⟩,fun _ _ => rfl⟩

theorem surfacePeriodRank (e : Γ ≃* WordGroup g) :
    Module.finrank ℂ (periodSpace Γ) = 2 * g := by
  obtain ⟨f,_⟩ := surfacePeriodCoordinates e
  rw [f.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

theorem genusIndex {S : Type} [TopologicalSpace S] (s : S)
    (h : Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g)
    (k : ℕ) (e : FundamentalGroup S s ≃* WordGroup k) : k = g := by
  have hk := surfacePeriodRank e
  omega

/-- Reverse loops once, since the edge model multiplies paths in traversal
order while the categorical fundamental group uses endomorphism order. -/
def orderCorrection {X : Type} [TopologicalSpace X] (x : X) :
    FundamentalGroup X x ≃* PiOne x where
  toFun a := (show PiOne x from a.asHom)⁻¹
  invFun a := FundamentalGroup.fromArrow (show PiOne x from a⁻¹)
  left_inv a := congrArg (fun b : PiOne x => FundamentalGroup.fromArrow b)
    (inv_inv (show PiOne x from a.asHom))
  right_inv a := inv_inv a
  map_mul' a b := mul_inv_rev (show PiOne x from b.asHom) (show PiOne x from a.asHom)

/-- The actual fundamental group of the edge presentation has the
specified period-space genus, including the empty-word case. -/
theorem modelSurfacePeriods (k : ℕ) :
    Module.finrank ℂ (periodSpace (FundamentalGroup (Surface k) (vertex k))) = 2 * k := by
  obtain ⟨_,_,_,e,_⟩ := edgePresentation k
  let h : FundamentalGroup (Surface k) (vertex k) ≃* WordGroup k :=
    (orderCorrection (vertex k)).trans e.symm
  exact surfacePeriodRank h

private theorem baseHomeoCancel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {x : X} {y : Y} (hf : f x = y) (hg : f.symm y = x) :
    Function.LeftInverse
      (FundamentalGroup.mapOfEq (⟨f.symm,f.symm.continuous⟩ : C(Y,X)) hg)
      (FundamentalGroup.mapOfEq (⟨f,f.continuous⟩ : C(X,Y)) hf) := by
  intro a
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  rcases a with ⟨a⟩
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (show Path.Homotopic.Quotient x x from a)
  congr 1
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  exact f.symm_apply_apply _

def baseHomeoEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {x : X} {y : Y} (hf : f x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y where
  toFun := FundamentalGroup.mapOfEq (⟨f,f.continuous⟩ : C(X,Y)) hf
  invFun := FundamentalGroup.mapOfEq (⟨f.symm,f.symm.continuous⟩ : C(Y,X))
    (f.symm_apply_eq.mpr hf.symm)
  left_inv := baseHomeoCancel f hf _
  right_inv := baseHomeoCancel f.symm _ hf
  map_mul' := map_mul _

/-- A homeomorphism from any member of the word family fixes the handle
count by the period definition, even if it initially misses the marked point. -/
theorem wordGenusUnique {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    (s : S) (h : Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g)
    (k : ℕ) (f : Surface k ≃ₜ S) : k = g := by
  obtain ⟨_,_,_,e,_⟩ := edgePresentation k
  let u := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected s (f (vertex k))
  let v := baseHomeoEquiv f (x := vertex k) rfl
  exact genusIndex s h k (((u.trans v.symm).trans (orderCorrection _)).trans e.symm)

/-- The edge model has period rank twice its handle count. For a
connected surface modeled on the complex plane, this identifies the
index of any realization with the genus defined via periods. -/
theorem modelGenusConsistency (k : ℕ) :
    Module.finrank ℂ (periodSpace (FundamentalGroup (Surface k) (vertex k))) = 2 * k ∧
    ∀ (S : Type) [TopologicalSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] (s : S) (g : ℕ),
      Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g →
      (Surface k ≃ₜ S) → k = g := by
  refine ⟨modelSurfacePeriods k, ?_⟩
  intro S _ _ _ s g h F
  have loc (x : S) : ∀ᶠ y in nhds x, Joined x y ∧ Joined y x := by
    let e := chartAt ℂ x
    have hx : x ∈ e.source := mem_chart_source ℂ x
    have hc := pathComponentIn_mem_nhds (e.open_target.mem_nhds (e.map_source hx))
    filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx) hc] with y hy hy'
    have hj : JoinedIn e.target (e x) (e y) := hy'
    have hxy := (hj.map e.continuousOn_symm).joined
    rw [e.left_inv hx,e.left_inv hy] at hxy
    exact ⟨hxy,hxy.symm⟩
  let _ : PathConnectedSpace S := ⟨inferInstance,
    PreconnectedSpace.induction₂' Joined loc ⟨fun _ _ _ a b => a.trans b⟩⟩
  exact wordGenusUnique s h k F

end
end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

