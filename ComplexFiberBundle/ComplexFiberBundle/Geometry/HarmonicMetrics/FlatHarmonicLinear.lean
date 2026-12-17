import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleHarmonicRepresentatives

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open NonlinearHodge.PaperGeometry.SemisimpleEnergy.GaugeDeformationComplex

namespace NzLean.HarmonicBundles

/- Nonlinear harmonic bundles, Theorem 6.32 (Theorem 1.16).
   This is the fixed-curve tangent calculation with the normalization of
   CTW (5.3). The geometry of arbitrary curve families, their moduli spaces
   and the nonabelian Hodge comparison remain to be constructed. -/

variable {H K Z F : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}
  (C : GaugeDeformationComplex (Z := Z) (F := F) adj)

/-- Restrict both complex modules to real scalars. At zero Beltrami
    differential, conjugation fixes real scalars, so the flat variation
    is real linear and remains so upon passage to flat cohomology. -/
noncomputable def flatHarmonicClassRealLinear :
    letI : Module ℝ C.HarmonicPairs := Module.compHom _ (algebraMap ℝ ℂ)
    letI : Module ℝ C.FlatH1 := Module.compHom _ (algebraMap ℝ ℂ)
    C.HarmonicPairs →ₗ[ℝ] C.FlatH1 := by
  letI : Module ℝ C.HarmonicPairs := Module.compHom _ (algebraMap ℝ ℂ)
  letI : Module ℝ C.FlatH1 := Module.compHom _ (algebraMap ℝ ℂ)
  refine { toFun := C.flatHarmonicClass, map_add' := ?_, map_smul' := ?_ }
  · intro r s
    unfold flatHarmonicClass
    rw [← map_add]
    apply congrArg C.flatBoundaries.mkQ
    apply Subtype.ext
    change flatVariation adj 0 (r.val + s.val) =
      flatVariation adj 0 r.val + flatVariation adj 0 s.val
    rw [flatVariation_zeroBeltrami, flatVariation_zeroBeltrami,
      flatVariation_zeroBeltrami, map_add, add_add_add_comm, smul_add]
  · intro a r
    change C.flatHarmonicClass ((a : ℂ) • r) = (a : ℂ) • C.flatHarmonicClass r
    unfold flatHarmonicClass
    rw [← map_smul]
    apply congrArg C.flatBoundaries.mkQ
    apply Subtype.ext
    change flatVariation adj 0 ((a : ℂ) • r.val) =
      (a : ℂ) • flatVariation adj 0 r.val
    rw [flatVariation_zeroBeltrami, flatVariation_zeroBeltrami,
      map_smulₛₗ, Complex.conj_ofReal, ← smul_add, smul_comm]

/-- The underlying function is precisely the existing flat harmonic class.
    The harmonic adjoint action corresponds to multiplication by minus i. -/
theorem flatHarmonicClassRealLinear_spec :
    (⇑(flatHarmonicClassRealLinear C) = C.flatHarmonicClass) ∧
      ∀ r : C.HarmonicPairs,
        flatHarmonicClassRealLinear C
          ⟨harmonicJ adj r.val, C.harmonicJ_mem_harmonicPairs r⟩ =
            (-Complex.I) • flatHarmonicClassRealLinear C r := by
  exact ⟨rfl, fun r => C.flatHarmonicClass_harmonicJ r⟩

end NzLean.HarmonicBundles
