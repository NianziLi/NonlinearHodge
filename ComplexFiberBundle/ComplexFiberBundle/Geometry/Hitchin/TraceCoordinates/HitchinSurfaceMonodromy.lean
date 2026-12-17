import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinRepresentedOrbitGerm
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinStructureGroupTransport

/-! # The surface relation for actual flat monodromy -/

noncomputable section

open CategoryTheory Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

universe u
variable {ι M A : Type u} [TopologicalSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
  {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {cover : TransportCover ι M} {family : ℝ → MatrixConnectionAtlas E cover A}

local notation "FG" => FundamentalGroupoid M

/-- Based loops obtained by transporting the chosen surface presentation. -/
def surfaceLoops {g : ℕ} {b : FG} (presentation : End b ≃* Weil.SurfaceGroup g) :
    Fin g × Bool → End b :=
  presentation.symm ∘ PresentedGroup.of

theorem surfaceLoops_generate {g : ℕ} {b : FG} (presentation : End b ≃* Weil.SurfaceGroup g) :
    Subgroup.closure (range (surfaceLoops presentation)) = ⊤ := by
  have rangeTop : presentation.symm.toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top.mpr presentation.symm.surjective
  change Subgroup.closure (range (presentation.symm.toMonoidHom ∘ PresentedGroup.of)) = ⊤
  rw [range_comp, ← MonoidHom.map_closure, PresentedGroup.closure_range_of,
    ← MonoidHom.range_eq_map, rangeTop]

namespace MatrixConnectionAtlas.FixedFrameFamily

variable (data : FixedFrameFamily family) (R : SmoothUnitRepresentation A W) (w : W)
  (lie : ∀ s i x, x ∈ ((family s).chart i).target → ∀ v,
    (family s).connection i x v ∈ R.stabilizerLie w)
  (changeMem : ∀ i j x, x ∈ cover.domain i → x ∈ cover.domain j →
    (family 0).change i j x ∈ R.stabilizer w)

/-- The represented monodromy of the actual flat connection family
on the single surface presentation. -/
def surfaceMonodromy {g : ℕ} {b : FG} (presentation : End b ≃* Weil.SurfaceGroup g)
    (s : ℝ) : Weil.SurfaceGroup g →* R.stabilizer w :=
  let based : End b →* R.stabilizer w := {
    toFun := fun f => ⟨(family s).transport f.asHom,
      data.transport_mem_structureGroup R w lie changeMem s f.asHom⟩
    map_one' := by
      apply Subtype.ext
      exact (family s).transport_id b
    map_mul' f h := by
      apply Subtype.ext
      exact (family s).transport_comp h.asHom f.asHom }
  based.comp presentation.symm.toMonoidHom

/-- The first variation of actual based monodromy, in the displayed
surface generators, is a Lie algebra tangent to the representation
equations. It is computed from the global transport variation. -/
theorem surfaceMonodromy_hasLieTangent {g : ℕ} {b : FG}
    (presentation : End b ≃* Weil.SurfaceGroup g) :
    let ρ := data.surfaceMonodromy R w lie changeMem presentation
    let D := surfaceRelationCLM (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w) (ρ 0)
    ∃ v : Fin g × Bool → R.stabilizerLie w, D v = 0 ∧
      ∀ j, data.transportVariation.variation (surfaceLoops presentation j).asHom =
        (v j : A) * (data.transportVariation.transport (surfaceLoops presentation j).asHom : A) := by
  exact R.surfaceFamily_hasLieTangent w (data.surfaceMonodromy R w lie changeMem presentation)
    (fun j => data.transportVariation.variation (surfaceLoops presentation j).asHom)
    (fun j => MatrixConnectionAtlas.hasDerivAt_transportVariation family data.differentiableFrame
      data.differentiableChange (surfaceLoops presentation j).asHom)

set_option maxHeartbeats 1000000 in
/-- A stationary monodromy orbit in the local chart is equivalent to
a global infinitesimal gauge on the fundamental groupoid, normalized
at the chosen base point by a Lie algebra element. -/
theorem surfaceMonodromy_orbitChart_stationary_iff {g : ℕ} {b : FG}
    [PathConnectedSpace M] [FiniteDimensional ℝ W]
    (presentation : End b ≃* Weil.SurfaceGroup g)
    (smooth : ContDiffAt ℝ ∞ R.action 1)
    (pairing : R.stabilizerLie w ≃ₗ[ℝ] Module.Dual ℝ (R.stabilizerLie w))
    (preserves : ∀ a x y, pairing (matrixAdjointOn (R.stabilizer w) (R.stabilizerLie w)
      (R.matrixAdjoint_mem w) a x)
      (matrixAdjointOn (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w) a y) = pairing x y)
    (finite : {a : R.stabilizer w | ∀ j,
      Commute a (data.surfaceMonodromy R w lie changeMem presentation 0 (PresentedGroup.of j))}.Finite)
    (transporters : HitchinSlice.OrbitTransportersNearIdentity (G := R.stabilizer w)
      (representedSurfacePoint (data.surfaceMonodromy R w lie changeMem presentation 0))) :
    let family := data.surfaceMonodromy R w lie changeMem presentation
    let K := (surfaceRelationCLM (R.stabilizer w) (R.stabilizerLie w)
      (R.matrixAdjoint_mem w) (family 0)).ker
    let Q := MulAction.orbitRel.Quotient (R.stabilizer w) (RepresentedSurface g (R.stabilizer w))
    let orbit := fun t => HitchinSlice.orbitMk (G := R.stabilizer w) (representedSurfacePoint (family t))
    ∃ S : Submodule ℝ K, ∃ U : Set S, ∃ V : Set Q, IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ orbit 0 ∈ V ∧
      ∃ e : U ≃ₜ V, ∃ label : ℝ → S,
        (∀ᶠ t in 𝓝 (0 : ℝ), ∃ ht : orbit t ∈ V, (e.symm ⟨orbit t,ht⟩ : S) = label t) ∧
        (HasDerivAt label 0 0 ↔ ∃ q : R.stabilizerLie w, ∃! z : FG → A, z b = q.val ∧
          ∀ {x y : FG} (f : x ⟶ y), data.transportVariation.variation f =
            z y * (data.transportVariation.transport f : A) - (data.transportVariation.transport f : A) * z x) := by
  let ρ := data.surfaceMonodromy R w lie changeMem presentation
  let chart := R.stabilizerExponentialChart w smooth
  have expMem (q : R.stabilizerLie w) : exponentialUnit q.val ∈ R.stabilizer w :=
    R.exponentialUnit_mem w q
  obtain ⟨v,_,hd⟩ := data.surfaceMonodromy_hasLieTangent R w lie changeMem presentation
  have rightD (j : Fin g × Bool) : HasRightDerivative (fun t => (ρ t (PresentedGroup.of j)).val)
      (v j).val := by
    change HasDerivAt (fun t => ((family t).transport (surfaceLoops presentation j).asHom : A))
      ((v j).val * (data.transportVariation.transport (surfaceLoops presentation j).asHom : A)) 0
    rw [← hd j]
    exact MatrixConnectionAtlas.hasDerivAt_transportVariation family data.differentiableFrame
      data.differentiableChange (surfaceLoops presentation j).asHom
  have centralizer := R.infinitesimalCentralizer_eq_zero_of_finite w (ρ 0) finite
  obtain ⟨S,⟨P⟩⟩ := surfaceRepresentation_solutionProduct chart (ρ 0) (R.matrixAdjoint_mem w)
    expMem pairing preserves centralizer
  obtain ⟨U,V,hU,h0,hV,hx,e,label,hLabel,stationary⟩ :=
    representedSurface_orbitChart_stationary_iff chart ρ (R.matrixAdjoint_mem w) expMem P transporters v rightD
  refine ⟨S,U,V,hU,h0,hV,hx,e,label,hLabel,stationary.trans ?_⟩
  apply exists_congr
  intro q
  rw [← data.transportVariation.existsUnique_gauge_iff_fundamentalGenerators
    b q.val (range (surfaceLoops presentation)) (surfaceLoops_generate presentation)]
  have translate (j : Fin g × Bool) :
      (v j).val = q.val - matrixAdjoint (ρ 0 (PresentedGroup.of j)).val q.val ↔
        data.transportVariation.variation (surfaceLoops presentation j).asHom =
          q.val * (data.transportVariation.transport (surfaceLoops presentation j).asHom : A) -
            (data.transportVariation.transport (surfaceLoops presentation j).asHom : A) * q.val := by
    let u := (ρ 0 (PresentedGroup.of j)).val
    change _ ↔ _ = q.val * (u : A) - (u : A) * q.val
    rw [hd j]
    change _ ↔ (v j).val * (u : A) = _
    have eq : (q.val - matrixAdjoint u q.val) * (u : A) = q.val * (u : A) - (u : A) * q.val := by
      rw [sub_mul,matrixAdjoint_apply,mul_assoc ((u : A) * q.val),
        ← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
    rw [← eq]
    constructor
    · exact congrArg (fun a : A => a * (u : A))
    · intro h
      have he := congrArg (fun a : A => a * (↑u⁻¹ : A)) h
      simpa only [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] using he
  constructor
  · intro h _ hj
    obtain ⟨j,rfl⟩ := hj
    exact (translate j).mp (h j)
  · intro h j
    exact (translate j).mpr (h _ (mem_range_self j))

end MatrixConnectionAtlas.FixedFrameFamily
end NonlinearHodge.PaperGeometry.RelativeHolonomy