import ComplexFiberBundle.Geometry.GaugeTheory.IsomonodromicGauge
import ComplexFiberBundle.Analysis.Elliptic.HitchinEllipticEstimates
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The joint deformation complex and its cohomology -/

noncomputable section

open Complex

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {H K Z F V M : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}

/-- In the Chern-Singer splitting the joint complex couples variation of
the curve with the fixed-curve complex. The contraction condition is
CTW Remark 4.11, with the factor (1/(2i)) included in `beltramiHiggs`. -/
structure JointDeformation (D : GaugeDeformationComplex (Z := Z) (F := F) adj)
    (V M : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M] where
  curveGauge : V →ₗ[ℂ] M
  vectorHiggs : V →ₗ[ℂ] Z
  beltramiHiggs : M →ₗ[ℂ] H × K
  contraction : ∀ v, beltramiHiggs (curveGauge v) = D.doubleZero (vectorHiggs v)

namespace JointDeformation

variable {D : GaugeDeformationComplex (Z := Z) (F := F) adj} (C : JointDeformation D V M)

/-- CTW Lemma 4.10 in coordinates ((2i\eta_V,v)) in degree zero and
(((\beta,\psi),\mu)) in degree one. -/
def gauge : Z × V →ₗ[ℂ] (H × K) × M :=
  (D.doubleZero.coprod (D.primeZero.comp C.vectorHiggs)).prod
    (C.curveGauge.comp (LinearMap.snd ℂ Z V))

/-- CTW Lemma 4.9, with the correction for the varying type of the
Higgs field absorbed in the Beltrami contraction. -/
def residual : (H × K) × M →ₗ[ℂ] F :=
  D.doubleOne.coprod (D.primeOne.comp C.beltramiHiggs)

@[simp] theorem gauge_apply (p : Z × V) :
    C.gauge p = (D.doubleZero p.1 + D.primeZero (C.vectorHiggs p.2), C.curveGauge p.2) :=
  rfl

@[simp] theorem residual_apply (p : (H × K) × M) :
    C.residual p = D.doubleOne p.1 + D.primeOne (C.beltramiHiggs p.2) :=
  rfl

/-- CTW Lemma 4.12. The mixed terms cancel by the anticommutation
identity in the Hitchin deformation complex. -/
theorem residual_gauge (p : Z × V) : C.residual (C.gauge p) = 0 := by
  rw [residual_apply, gauge_apply]
  change D.doubleOne (D.doubleZero p.1 + D.primeZero (C.vectorHiggs p.2)) +
    D.primeOne (C.beltramiHiggs (C.curveGauge p.2)) = 0
  rw [map_add, D.double_sq, zero_add, C.contraction, D.anticommute, neg_add_cancel]

/-- Vanishing in degree zero for the fixed-curve complex follows from
the stable mixed kernel condition. -/
theorem fixedGauge_injective (D : GaugeDeformationComplex (Z := Z) (F := F) adj) : Function.Injective D.doubleZero := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro ζ h
  apply D.stable
  rw [D.anticommute, h, map_zero, neg_zero]


/-- Serre duality identifies the fixed-curve degree-two obstruction
space with the dual of the infinitesimal automorphisms. This turns
the fixed-curve degree-zero vanishing into surjectivity. -/
theorem fixedResidual_surjective_of_serre_duality
    (D : GaugeDeformationComplex (Z := Z) (F := F) adj)
    (duality : (F ⧸ LinearMap.range D.doubleOne) ≃ₗ[ℂ] (LinearMap.ker D.doubleZero →ₗ[ℂ] ℂ)) :
    Function.Surjective D.doubleOne := by
  intro f
  let P := LinearMap.range D.doubleOne
  have eq : duality (P.mkQ f) = duality 0 := by
    apply LinearMap.ext
    intro u
    have hu : (u : Z) = 0 :=
      fixedGauge_injective D (by rw [map_zero]; exact u.property)
    rw [show u = 0 from Subtype.ext hu, map_zero, map_zero]
  exact (Submodule.Quotient.mk_eq_zero P).mp (duality.injective eq)

/-- Vanishing in degree zero for the joint complex, given vanishing in
degree zero for the curve. -/
theorem gauge_injective (base : Function.Injective C.curveGauge) : Function.Injective C.gauge := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p h
  have p₂ : p.2 = 0 := base (by simpa using congrArg Prod.snd h)
  have p₁ : p.1 = 0 := fixedGauge_injective D (by simpa [p₂] using congrArg Prod.fst h)
  exact Prod.ext p₁ p₂

/-- The surjectivity input is vanishing in degree two for the fixed
curve, which CTW obtain by Serre duality. -/
theorem residual_surjective (fixed : Function.Surjective D.doubleOne) :
    Function.Surjective C.residual := by
  intro f
  obtain ⟨u,hu⟩ := fixed f
  exact ⟨(u,0), by simpa using hu⟩

def fixedBoundaries (D : GaugeDeformationComplex (Z := Z) (F := F) adj) : Submodule ℂ (LinearMap.ker D.doubleOne) :=
  LinearMap.range (D.doubleZero.codRestrict (LinearMap.ker D.doubleOne) D.double_sq)

def jointBoundaries : Submodule ℂ (LinearMap.ker C.residual) :=
  LinearMap.range (C.gauge.codRestrict (LinearMap.ker C.residual) C.residual_gauge)

abbrev FixedH1 (D : GaugeDeformationComplex (Z := Z) (F := F) adj) := (LinearMap.ker D.doubleOne) ⧸ (fixedBoundaries D)
abbrev JointH1 := (LinearMap.ker C.residual) ⧸ C.jointBoundaries
abbrev CurveH1 := M ⧸ LinearMap.range C.curveGauge

private def includeCocycle : LinearMap.ker D.doubleOne →ₗ[ℂ] LinearMap.ker C.residual :=
  ((LinearMap.inl ℂ (H × K) M).comp (LinearMap.ker D.doubleOne).subtype).codRestrict
    (LinearMap.ker C.residual) (fun u => by
      change C.residual ((u : H × K),0) = 0
      have hu : D.doubleOne (u : H × K) = 0 := u.property
      simp [hu])

private def projectCocycle : LinearMap.ker C.residual →ₗ[ℂ] M :=
  (LinearMap.snd ℂ (H × K) M).comp (LinearMap.ker C.residual).subtype

/-- The fixed-curve cocycle induces the corresponding joint cocycle. -/
def includeH1 : FixedH1 D →ₗ[ℂ] C.JointH1 :=
  (fixedBoundaries D).liftQ (C.jointBoundaries.mkQ.comp C.includeCocycle) (fun u hu => by
    obtain ⟨ζ,hζ⟩ := hu
    change C.jointBoundaries.mkQ (C.includeCocycle u) = 0
    apply (Submodule.Quotient.mk_eq_zero C.jointBoundaries).2
    refine ⟨(ζ,0), Subtype.ext ?_⟩
    change C.gauge (ζ,0) = ((u : H × K),0)
    have eq : D.doubleZero ζ = (u : H × K) := congrArg Subtype.val hζ
    simp [eq])

/-- Project a joint class to its Beltrami class on the base curve. -/
def projectH1 : C.JointH1 →ₗ[ℂ] C.CurveH1 :=
  C.jointBoundaries.liftQ ((LinearMap.range C.curveGauge).mkQ.comp C.projectCocycle)
    (fun u hu => by
      obtain ⟨p,hp⟩ := hu
      change (LinearMap.range C.curveGauge).mkQ ((u : (H × K) × M).2) = 0
      apply (Submodule.Quotient.mk_eq_zero (LinearMap.range C.curveGauge)).2
      exact ⟨p.2, congrArg (fun w : LinearMap.ker C.residual => (w : (H × K) × M).2) hp⟩)

@[simp] theorem includeH1_mk (u : LinearMap.ker D.doubleOne) :
    C.includeH1 ((fixedBoundaries D).mkQ u) = C.jointBoundaries.mkQ (C.includeCocycle u) := rfl

@[simp] theorem projectH1_mk (u : LinearMap.ker C.residual) :
    C.projectH1 (C.jointBoundaries.mkQ u) = (LinearMap.range C.curveGauge).mkQ ((u : (H × K) × M).2) :=
  rfl

theorem includeH1_injective (base : Function.Injective C.curveGauge) : Function.Injective C.includeH1 := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨u,rfl⟩ := (fixedBoundaries D).mkQ_surjective a
  rw [C.includeH1_mk] at ha
  obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero C.jointBoundaries).1 ha
  have hp₀ : C.gauge p = ((u : H × K),0) := congrArg Subtype.val hp
  have p₂ : p.2 = 0 := base (by simpa using congrArg Prod.snd hp₀)
  apply (Submodule.Quotient.mk_eq_zero (fixedBoundaries D)).2
  refine ⟨p.1, Subtype.ext ?_⟩
  change D.doubleZero p.1 = (u : H × K)
  simpa [p₂] using congrArg Prod.fst hp₀

theorem projectH1_surjective (fixed : Function.Surjective D.doubleOne) :
    Function.Surjective C.projectH1 := by
  intro a
  obtain ⟨μ,rfl⟩ := (LinearMap.range C.curveGauge).mkQ_surjective a
  obtain ⟨u,hu⟩ := fixed (-D.primeOne (C.beltramiHiggs μ))
  have h : (u,μ) ∈ LinearMap.ker C.residual := by
    change C.residual (u,μ) = 0
    rw [residual_apply, hu, neg_add_cancel]
  exact ⟨C.jointBoundaries.mkQ ⟨(u,μ),h⟩, rfl⟩

theorem include_project_exact : LinearMap.range C.includeH1 = LinearMap.ker C.projectH1 := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨u,rfl⟩ := (fixedBoundaries D).mkQ_surjective a
    change C.projectH1 (C.includeH1 ((fixedBoundaries D).mkQ u)) = 0
    rw [C.includeH1_mk, C.projectH1_mk]
    exact map_zero _
  · intro a ha
    obtain ⟨u,rfl⟩ := C.jointBoundaries.mkQ_surjective a
    change C.projectH1 (C.jointBoundaries.mkQ u) = 0 at ha
    rw [C.projectH1_mk] at ha
    obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range C.curveGauge)).1 ha
    let b : LinearMap.ker C.residual :=
      C.gauge.codRestrict (LinearMap.ker C.residual) C.residual_gauge (0,v)
    have second : ((u - b : LinearMap.ker C.residual) : (H × K) × M).2 = 0 := by
      change (u : (H × K) × M).2 - (C.gauge (0,v)).2 = 0
      simp [hv]
    let f := ((u - b : LinearMap.ker C.residual) : (H × K) × M).1
    have eq : (f,0) = ((u - b : LinearMap.ker C.residual) : (H × K) × M) :=
      Prod.ext rfl second.symm
    have hf : f ∈ LinearMap.ker D.doubleOne := by
      have hz : C.residual (f,0) = 0 := eq ▸ (u - b).property
      simpa using hz
    refine ⟨(fixedBoundaries D).mkQ ⟨f,hf⟩, ?_⟩
    rw [C.includeH1_mk]
    apply (Submodule.Quotient.eq _).2
    have incl : C.includeCocycle (⟨f,hf⟩ : LinearMap.ker D.doubleOne) = u - b := Subtype.ext eq
    rw [incl, show u - b - u = -b by abel]
    exact C.jointBoundaries.neg_mem ⟨(0,v),rfl⟩

/-- CTW Lemma 4.13 in the Chern-Singer coordinates. The degree-zero
condition for the curve and Serre-duality vanishing in degree two
for the fixed curve are explicit inputs. -/
theorem cohomology_exact (base : Function.Injective C.curveGauge)
    (fixed : Function.Surjective D.doubleOne) :
    Function.Injective C.gauge ∧ Function.Surjective C.residual ∧
      Function.Injective C.includeH1 ∧ LinearMap.range C.includeH1 = LinearMap.ker C.projectH1 ∧
      Function.Surjective C.projectH1 :=
  ⟨C.gauge_injective base, C.residual_surjective fixed,
    C.includeH1_injective base, C.include_project_exact, C.projectH1_surjective fixed⟩


theorem cohomology_exact_of_serre_duality (base : Function.Injective C.curveGauge)
    (duality : (F ⧸ LinearMap.range D.doubleOne) ≃ₗ[ℂ] (LinearMap.ker D.doubleZero →ₗ[ℂ] ℂ)) :
    Function.Injective C.gauge ∧ Function.Surjective C.residual ∧
      Function.Injective C.includeH1 ∧ LinearMap.range C.includeH1 = LinearMap.ker C.projectH1 ∧
      Function.Surjective C.projectH1 :=
  C.cohomology_exact base (fixedResidual_surjective_of_serre_duality D duality)

section HilbertRealization

variable {G E Y W : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The joint cohomology calculation supplies the injectivity and
surjectivity in the bounded realization. The gauge estimate with a
compact remainder supplies closed range. -/
def toHilbertDeformation
    (gauge : G →L[ℂ] E) (residual : E →L[ℂ] Y)
    (zeroCoordinates : G ≃ₗ[ℂ] Z × V) (oneCoordinates : E ≃ₗ[ℂ] (H × K) × M)
    (twoCoordinates : Y ≃ₗ[ℂ] F)
    (gauge_formula : ∀ u, oneCoordinates (gauge u) = C.gauge (zeroCoordinates u))
    (residual_formula : ∀ u, twoCoordinates (residual u) = C.residual (oneCoordinates u))
    (base : Function.Injective C.curveGauge)
    (duality : (F ⧸ LinearMap.range D.doubleOne) ≃ₗ[ℂ] (LinearMap.ker D.doubleZero →ₗ[ℂ] ℂ))
    (remainder : G →L[ℂ] W) (compact : IsCompactOperator remainder) {K₀ : NNReal}
    (estimate : ∀ u, ‖u‖ ≤ K₀ * (‖gauge u‖ + ‖remainder u‖)) :
    HitchinSlice.HilbertDeformation (𝕜 := ℂ) G E Y := by
  have h := C.cohomology_exact_of_serre_duality base duality
  have injective : Function.Injective gauge := by
    intro u v eq
    apply zeroCoordinates.injective
    apply h.1
    rw [← gauge_formula u, ← gauge_formula v, eq]
  have lower := HitchinSlice.exists_lowerBound_of_compactRemainder gauge remainder injective compact estimate
  refine { gauge := gauge
           residual := residual
           complex := ?_
           gauge_injective := injective
           gauge_closed := (gauge.antilipschitz_of_bound lower.choose_spec).isClosed_range gauge.uniformContinuous
           residual_surjective := ?_ }
  · intro u
    apply twoCoordinates.injective
    rw [residual_formula, gauge_formula, C.residual_gauge, map_zero]
  · intro y
    obtain ⟨v,hv⟩ := h.2.1 (twoCoordinates y)
    obtain ⟨u,hu⟩ := oneCoordinates.surjective v
    refine ⟨u, twoCoordinates.injective ?_⟩
    rw [residual_formula, hu, hv]

end HilbertRealization

end JointDeformation

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
