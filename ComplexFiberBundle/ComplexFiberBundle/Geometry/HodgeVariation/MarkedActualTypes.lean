import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalGauge
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability
import ComplexFiberBundle.Geometry.HodgeVariation.ActualSmoothTypes

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

variable {S T G Z κ η : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}

omit [Group G] in
theorem SmoothGroupAt.marked (a : T ≃ₜ S) {f : S → G} {x : T}
    (h : SmoothGroupAt D H f (a x)) : SmoothGroupAt (markedSurface a D) H (f ∘ a) x := by
  refine ⟨h.1.comp a.continuous.continuousAt, ?_⟩
  intro i j hi hj
  change ContDiffAt ℝ ∞ (fun z => H.c j (f (a (a.symm ((D.c i).symm z))))) (D.c i (a x))
  simp only [a.apply_symm_apply]
  exact h.2 i j hi.2 hj

omit [Group G] in
theorem SmoothGroupAt.unmarked (a : T ≃ₜ S) {g : T → G} {x : S}
    (h : SmoothGroupAt (markedSurface a D) H g (a.symm x)) :
    SmoothGroupAt D H (g ∘ a.symm) x := by
  refine ⟨h.1.comp a.symm.continuous.continuousAt, ?_⟩
  intro i j hi hj
  have hx : a (a.symm x) ∈ (D.c i).source := by rwa [a.apply_symm_apply]
  have hs := h.2 i j ⟨mem_univ _,hx⟩ hj
  change ContDiffAt ℝ ∞ ((H.c j) ∘ (g ∘ a.symm) ∘ (D.c i).symm)
    (D.c i (a (a.symm x))) at hs
  rwa [a.apply_symm_apply] at hs

namespace Presentation

private theorem data_eq {P Q : Presentation D H}
    (hu : ∀ x y, y ∈ P.U x ↔ y ∈ Q.U x)
    (hf : ∀ i x, P.frame i x = Q.frame i x) : P = Q := by
  have he : P.U = Q.U := funext fun x => Set.ext (hu x)
  have he' : P.frame = Q.frame := funext fun i => funext (hf i)
  cases P
  cases Q
  cases he
  cases he'
  rfl

/-- Reindex the frames as well as the points of the marked surface. -/
def marked (a : T ≃ₜ S) (P : Presentation D H) : Presentation (markedSurface a D) H where
  U i := a ⁻¹' P.U (a i)
  op i := (P.op (a i)).preimage a.continuous
  mem i := P.mem (a i)
  frame i x := P.frame (a i) (a x)
  smooth i j x hi hj := (P.smooth (a i) (a j) (a x) hi hj).marked a

def unmarked (a : T ≃ₜ S) (P : Presentation (markedSurface a D) H) : Presentation D H where
  U i := a.symm ⁻¹' P.U (a.symm i)
  op i := (P.op (a.symm i)).preimage a.symm.continuous
  mem i := P.mem (a.symm i)
  frame i x := P.frame (a.symm i) (a.symm x)
  smooth i j x hi hj := (P.smooth (a.symm i) (a.symm j) (a.symm x) hi hj).unmarked a

def markedEquiv (a : T ≃ₜ S) (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η) :
    Presentation D H ≃ Presentation (markedSurface a D) H where
  toFun := marked a
  invFun := unmarked a
  left_inv P := by
    apply data_eq <;> intros <;> simp [marked,unmarked]
  right_inv P := by
    apply data_eq <;> intros <;> simp [marked,unmarked]

theorem related_marked (a : T ≃ₜ S) (P Q : Presentation D H) :
    P.Related Q ↔ (marked a P).Related (marked a Q) := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h ∘ a, fun x => (hh (a x)).marked a⟩
  · rintro ⟨h,hh⟩
    refine ⟨h ∘ a.symm,fun x => ?_⟩
    simpa only [marked,Function.comp_def,a.apply_symm_apply] using
      (hh (a.symm x)).unmarked a

end Presentation

open Presentation

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

/-- The marking identifies all smooth bundle types, independently of
any external choice of labels. -/
def markedTypeEquiv (a : T ≃ₜ S) (D : Charts S (Fin 2 → ℝ) κ)
    (hg : ComplexSemisimple H e) : BundleType D hg ≃ BundleType (markedSurface a D) hg :=
  Quotient.congr (markedEquiv a D H) (related_marked a)

theorem markedTypeEquiv_typeOf (a : T ≃ₜ S) (hg : ComplexSemisimple H e)
    (P : Presentation D H) :
    markedTypeEquiv a D hg (typeOf hg P) = typeOf hg (marked a P) := rfl

variable {P E ι : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas P E S G ι}

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
/-- Compare the two choices of frame above each point. The pointwise change
of reference need not be continuous. In fixed local frames it is smooth by
the smooth section criterion. -/
theorem marked_ofPrincipal_related (a : T ≃ₜ S) (h : Principal A D H) :
    (marked a (ofPrincipal h)).Related (ofPrincipal (markedPullback_principal a h)) := by
  let h' := markedPullback_principal a h
  let r := fun y => (patch h' y).ρ ((patch h (a y)).σ (a y))
  refine ⟨r,fun x => ?_⟩
  let C := patch h (a x)
  let τ := C.σ ∘ a
  have hv : ∀ᶠ y in 𝓝 x, a y ∈ C.V :=
    a.continuous.continuousAt.eventually (C.op.eventually_mem C.mem)
  have hπ : ∀ᶠ y in 𝓝 x, (markedPullbackAtlas a A).π (τ y) = y := by
    filter_upwards [hv] with y hy
    change a.symm (A.π (C.σ (a y))) = y
    rw [C.projects _ hy,a.symm_apply_apply]
  have hc : ContinuousAt τ x :=
    (C.cont.continuousAt (C.op.mem_nhds C.mem)).comp a.continuous.continuousAt
  have hs : ∀ i j, x ∈ ((markedSurface a D).c i).source → τ x ∈ (A.c j).source →
      ContDiffAt ℝ ∞ ((A.c j) ∘ τ ∘ ((markedSurface a D).c i).symm)
        ((markedSurface a D).c i x) := by
    intro i j hi hj
    change ContDiffAt ℝ ∞ (fun z => A.c j (C.σ (a (a.symm ((D.c i).symm z))))) (D.c i (a x))
    simp only [a.apply_symm_apply]
    exact liftSmooth h C ((D.c i).map_source hi.2) ((D.c i).left_inv hi.2) hj
  apply (section_smooth h' τ hπ hc hs).congr
  filter_upwards [hv] with y hy
  let B := patch h (a y)
  have eq : τ y = A.R (B.ρ (τ y)) (B.σ (a y)) := by
    have hp : A.π (τ y) = a y := C.projects _ hy
    have ht := B.trivial (τ y) (by rw [hp]; exact B.mem)
    rwa [hp,eq_comm] at ht
  have hp : (markedPullbackAtlas a A).π (B.σ (a y)) = y := by
    change a.symm (A.π (B.σ (a y))) = y
    rw [B.projects _ B.mem,a.symm_apply_apply]
  have ratio : (r y)⁻¹ * (patch h' y).ρ (τ y) = B.ρ (τ y) := frame_ratio h' hp eq
  change ((ofPrincipal h').frame x y)⁻¹ * r y * B.ρ (τ y) =
    ((ofPrincipal h').frame x y)⁻¹ * (patch h' y).ρ (τ y)
  rw [mul_assoc,← ratio,mul_inv_cancel_left]

/-- The intrinsic index of the actual pullback principal bundle is
the image of the original index under transport by the marking. -/
theorem markedTypeEquiv_ofPrincipal (a : T ≃ₜ S) (hg : ComplexSemisimple H e)
    (h : Principal A D H) :
    markedTypeEquiv a D hg (typeOf hg (ofPrincipal h)) =
      typeOf hg (ofPrincipal (markedPullback_principal a h)) :=
  (typeOf_eq_iff hg).2 (marked_ofPrincipal_related a h)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end

noncomputable section
open Set
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

universe u v w

variable {S T κ : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {D : Charts S (Fin 2 → ℝ) κ}

private theorem charts_eq {D₁ D₂ : Charts S (Fin 2 → ℝ) κ}
    (h : D₁.c = D₂.c) : D₁ = D₂ := by
  cases D₁
  cases D₂
  cases h
  rfl

/-- A marking followed by its inverse restores the original smooth charts. -/
theorem markedSurface_symm (a : T ≃ₜ S) (D : Charts S (Fin 2 → ℝ) κ) :
    markedSurface a.symm (markedSurface a D) = D := by
  apply charts_eq
  funext i
  apply OpenPartialHomeomorph.ext
  · intro x
    change D.c i (a (a.symm x)) = D.c i x
    rw [a.apply_symm_apply]
  · intro z
    change a (a.symm ((D.c i).symm z)) = (D.c i).symm z
    rw [a.apply_symm_apply]
  · ext x
    change (x ∈ univ ∧ a.symm x ∈ univ ∧ a (a.symm x) ∈ (D.c i).source) ↔
      x ∈ (D.c i).source
    simp

variable {G Z η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

/-- Transport a principal bundle using the second projection of the
fiber product, retaining its total space and all right translations. -/
def pullModel (a : T ≃ₜ S) (P : Model.{u,v,w} D H) : Model.{u,v,w} (markedSurface a D) H where
  Total := P.Total
  E := P.E
  Idx := P.Idx
  A := markedPullbackAtlas a P.A
  pr := markedPullback_principal a P.pr

def pushModel (a : T ≃ₜ S) (Q : Model.{u,v,w} (markedSurface a D) H) : Model.{u,v,w} D H where
  Total := Q.Total
  E := Q.E
  Idx := Q.Idx
  A := markedPullbackAtlas a.symm Q.A
  pr := by
    have h := markedPullback_principal a.symm Q.pr
    rw [markedSurface_symm] at h
    exact h

theorem pull_pushModel (a : T ≃ₜ S) (Q : Model.{u,v,w} (markedSurface a D) H) :
    pullModel a (pushModel a Q) = Q := by
  cases Q
  simp only [pullModel,pushModel,markedPullbackAtlas,Function.comp_def,
    Homeomorph.symm_symm,Homeomorph.symm_apply_apply]

theorem push_pullModel (a : T ≃ₜ S) (P : Model.{u,v,w} D H) :
    pushModel a (pullModel a P) = P := by
  cases P
  simp only [pullModel,pushModel,markedPullbackAtlas,Function.comp_def,
    Homeomorph.symm_symm,Homeomorph.apply_symm_apply]

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

theorem markedTypeEquiv_classOf (a : T ≃ₜ S) (hg : ComplexSemisimple H e)
    (P : Model.{u,v,w} D H) :
    markedTypeEquiv a D hg (Model.classOf hg P) = Model.classOf hg (pullModel a P) :=
  markedTypeEquiv_ofPrincipal a hg P.pr

/-- The marking restricts to an equivalence of the classes realized
by actual principal bundles. Realizability in the reverse direction
follows by pulling back the bundle along the inverse marking. -/
def markedIndexEquiv (a : T ≃ₜ S) (D : Charts S (Fin 2 → ℝ) κ)
    (hg : ComplexSemisimple H e) :
    Model.Index.{u,v,w} D hg ≃ Model.Index.{u,v,w} (markedSurface a D) hg := by
  apply (markedTypeEquiv a D hg).subtypeEquiv
  intro z
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨pullModel a P,(markedTypeEquiv_classOf a hg P).symm⟩
  · rintro ⟨Q,hQ⟩
    refine ⟨pushModel a Q,(markedTypeEquiv a D hg).injective ?_⟩
    rw [markedTypeEquiv_classOf,pull_pushModel]
    exact hQ

theorem markedIndexEquiv_label (a : T ≃ₜ S) (hg : ComplexSemisimple H e)
    (P : Model.{u,v,w} D H) :
    markedIndexEquiv a D hg (Model.label hg P) = Model.label hg (pullModel a P) :=
  Subtype.ext (markedTypeEquiv_classOf a hg P)

theorem markedIndexEquiv_symm_label (a : T ≃ₜ S) (hg : ComplexSemisimple H e)
    (Q : Model.{u,v,w} (markedSurface a D) H) :
    (markedIndexEquiv a D hg).symm (Model.label hg Q) = Model.label hg (pushModel a Q) := by
  apply (markedIndexEquiv a D hg).injective
  rw [Equiv.apply_symm_apply,markedIndexEquiv_label,pull_pushModel]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
