import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHodgeHomeomorphism
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonAllProducts
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarNormalization

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  {H : Charts G Z η} {k : η} {c : κ → OpenPartialHomeomorph S ℂ}
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}


theorem Same.scalar {a : ℂ} (ha : a ≠ 0) {δ : Type*} [NormedAddCommGroup δ] [NormedSpace ℂ δ]
    {κ' : Type*} {c' : κ' → OpenPartialHomeomorph S ℂ}
    {x : stableClasses A c H k M} {y : stableClasses B c' H k δ}
    (h : Same x y) : Same (scaleClass ha x) (scaleClass ha y) := by
  obtain ⟨u,v,rfl,rfl,hg⟩ := h
  exact ⟨⟨_,rescale_stable ha u.property⟩,⟨_,rescale_stable ha v.property⟩,
    rfl,rfl,hg.rescale_gauge a⟩
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

open SmoothModel Isom
namespace Relative

variable (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {a : ℂ} (ha : a ≠ 0)


/-- Scalar multiplication on a marked neighborhood is defined by
scaling the actual fiberwise Higgs tensor in every bundle type. -/
def scalePatch (ha : a ≠ 0) (s : S) :
    Actual ss R s ≃ Actual ss R s :=
  scaleTotal _ _ _ _ ha

def scaleCenter (ha : a ≠ 0) (s : S) :
    Center ss R s ≃ Center ss R s :=
  (fixedIndex ss R s).trans ((scaleAt _ _ _ _ ha _).trans (fixedIndex ss R s).symm)

def scaleDol (ha : a ≠ 0) : Total ss R ≃ Total ss R :=
  Equiv.sigmaCongrRight (scaleCenter ss R ha)

theorem center_scale (s : S) (x : Center ss R s) :
    fixedIndex ss R s (scaleCenter ss R ha s x) =
      scaleAt _ _ _ _ ha _ (fixedIndex ss R s x) := by
  rw [scaleCenter,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem scaled_representative (s : S) (z : Actual ss R s)
    (x : Center ss R z.2.1.val) (hx : SameBundle ss R s z x) :
    SameBundle ss R s (scalePatch ss R ha s z)
      (scaleCenter ss R ha z.2.1.val x) := by
  unfold SameBundle
  change Same (scaleClass ha z.2.2.val.val)
    (fixedIndex ss R z.2.1.val (scaleCenter ss R ha z.2.1.val x)).2.val.val
  rw [center_scale]
  change Same (scaleClass ha z.2.2.val.val)
    (scaleClass ha (fixedIndex ss R z.2.1.val x).2.val.val)
  exact Same.scalar ha hx

variable (m : Identified ss R)

theorem put_spec (s : S) (z : Actual ss R s) :
    SameBundle ss R s z (put ss R m s z).2 :=
  Classical.choose_spec (m s z).exists

theorem scale_inclusion (s : S) (z : Actual ss R s) :
    scaleDol ss R ha (put ss R m s z) =
      put ss R m s (scalePatch ss R ha s z) := by
  apply congrArg (Sigma.mk z.2.1.val)
  exact (m s (scalePatch ss R ha s z)).unique (scaled_representative ss R ha s z _ (put_spec ss R m s z))
    (put_spec ss R m s (scalePatch ss R ha s z))

theorem scale_continuous :
    let _ := naturalTopology ss R m
    Continuous (scaleDol ss R ha) := by
  let _ := naturalTopology ss R m
  refine ⟨?_⟩
  intro V hv s D q hq
  have hz : actualPlots ss R s D (fun t => scalePatch ss R ha s (q t)) :=
    (scaled_total ha _ _ _ _ (R s).M).1 D q hq
  have he : scaleDol ss R ha ∘ put ss R m s =
      put ss R m s ∘ scalePatch ss R ha s :=
    funext (scale_inclusion ss R ha m s)
  change IsOpen ((scaleDol ss R ha ∘ put ss R m s ∘ q) ⁻¹' V)
  rw [← Function.comp_assoc,he]
  exact hv s D _ hz

theorem scale_inverse : (scaleDol ss R ha).symm = scaleDol ss R (inv_ne_zero ha) := by
  exact Equiv.ext fun _ => rfl

def scaleHomeomorph (ha : a ≠ 0) (m : Identified ss R) :
    let _ := naturalTopology ss R m
    Total ss R ≃ₜ Total ss R := by
  let _ := naturalTopology ss R m
  refine ⟨scaleDol ss R ha,scale_continuous ss R ha m,?_⟩
  change Continuous (scaleDol ss R ha).symm
  rw [scale_inverse]
  exact scale_continuous ss R (inv_ne_zero ha) m

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

open SmoothModel Isom
namespace Relative

variable (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {a : ℂ} (ha : a ≠ 0)


variable {K : Subgroup G} (σ : Cartan L K)

def ScalarReadout (σ : Cartan L K) {a : ℂ} (ha : a ≠ 0)
    (F : Total ss R → DifferentialModuli.SmoothPart L (curveCoordinates A)) : Prop :=
  ∀ s (x : Center ss R s) (y : FiberSpace L (curveCoordinates A) s),
    F ⟨s,x⟩ = y.val ↔ reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      (scaleClass (H := hodgeGroup L) (k := (1:G)) ha (fixedIndex ss R s x).2.val.val) (flatValue y)

variable {h : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s}
    (m : Identified ss R)

theorem homeomorphism_scalar (hc : FixedHodge ss R h K σ) :
    let _ := naturalTopology ss R m
    ∀ H : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
    (∀ s x, H ⟨s,x⟩ = (h s x).val) →
    let F := (scaleHomeomorph ss R ha m).trans H
    (∀ x, (F x).val.1 = x.1) ∧ ScalarReadout ss R σ ha F ∧
      ∀ s z, F (put ss R m s z) = H (put ss R m s (scalePatch ss R ha s z)) := by
  let _ := naturalTopology ss R m
  intro _ H hf F
  refine ⟨?_,?_,?_⟩
  · rintro ⟨s,x⟩
    change (H ⟨s,scaleCenter ss R ha s x⟩).val.1 = s
    rw [hf]
    exact (h s _).property
  · intro s x y
    change H ⟨s,scaleCenter ss R ha s x⟩ = y.val ↔ _
    rw [hf,Subtype.val_inj,hc s,center_scale]
    rfl
  · intro s z
    exact congrArg H (scale_inclusion ss R ha m s z)

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

open SmoothModel Isom
namespace Relative


variable (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)

/-- Both normalized comparisons on the original curve family.
The hypotheses are those of the global comparison, with exactly its
Cartan adjoint and fixed-curve correspondence. -/
theorem normalized_marked_comparisons (ss : SemisimpleGroup G) :
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    FixedHodge ss R H K σ →
    FixedInjective ss R K σ →
    CharacterValues ss R c χ σ.adjoint K →
    Background ss R c χ K σ →
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ s x, F ⟨s,x⟩ = (H s x).val) ∧
        (∀ s, let _ := familyTopology ((R s).actualPlots ss)
          Topology.IsOpenEmbedding (put ss R m s)) ∧
        (∀ {a : ℂ} (ha : a ≠ 0),
          let T := (scaleHomeomorph ss R ha m).trans F
          (∀ x, (T x).val.1 = x.1) ∧ ScalarReadout ss R σ ha T ∧
          ∀ s z, T (put ss R m s z) =
            ((legal s).originalMap ss (χ s) (H s) (scalePatch ss R ha s z)).val) ∧
        ScalarReadout ss R σ factor_nonzero ((scaleHomeomorph ss R factor_nonzero m).trans F) ∧
        ScalarReadout ss R σ (neg_ne_zero.mpr factor_nonzero)
          ((scaleHomeomorph ss R (neg_ne_zero.mpr factor_nonzero) m).trans F) := by
  intro R c legal H Y χ K σ hh hi hv bg
  obtain ⟨m,F,_,hf,_,hp⟩ := relativeHodgeHomeomorphism A genus L ss H χ K σ hh hi hv bg
  let _ := naturalTopology ss R m
  have h {a : ℂ} (ha : a ≠ 0) := homeomorphism_scalar ss R ha σ m hh F hf
  refine ⟨m,F,hf,fun s => (hp s).1,?_,(h factor_nonzero).2.1,
    (h (neg_ne_zero.mpr factor_nonzero)).2.1⟩
  intro a ha T
  exact ⟨(h ha).1,(h ha).2.1,fun s z => ((h ha).2.2 s z).trans ((hp s).2.2 _)⟩

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

open SmoothModel Isom
namespace Relative


variable (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)

section
variable {D : Type*} (p : Plots D) (f : D ≃ D)
    (h : ∀ P q, p P q ↔ p P (fun t => f (q t)))

include h in
theorem inverse_param (P : Parameter) (q : P.Pts → D) :
    p P q ↔ p P (fun t => f.symm (q t)) := by
  simpa only [Equiv.apply_symm_apply] using (h P (fun t => f.symm (q t))).symm

/-- Move a genuine geometric chart by an invertible change preserving
the analytic family plots. -/
def reparametrize (h : ∀ P q, p P q ↔ p P (fun t => f (q t)))
    (C : GeometricChart p) : GeometricChart p where
  D := C.D
  openD := C.openD
  c := f ∘ C.c
  inj := f.injective.comp C.inj
  open_iff V := by
    rw [← C.open_iff,Set.image_comp]
    constructor
    · intro hv P q hq
      have he := hv P _ ((h P q).mp hq)
      rwa [show (fun t => f (q t)) ⁻¹' (f '' (C.c '' V)) = q ⁻¹' (C.c '' V) by
        ext t
        exact f.injective.mem_set_image] at he
    · intro hv P q hq
      have he := hv P _ ((inverse_param p f h P q).mp hq)
      have eq : q ⁻¹' (f '' (C.c '' V)) = (fun t => f.symm (q t)) ⁻¹' (C.c '' V) := by
        ext t
        change q t ∈ f '' (C.c '' V) ↔ f.symm (q t) ∈ C.c '' V
        rw [Equiv.image_eq_preimage_symm]
        rfl
      rw [eq]
      exact he
  read := fun P q hq => C.read P q ((h P _).mpr hq)
  descend := by
    intro P F a b c u hu Q k hk g hg
    exact C.descend P F (fun y x => u y (f x))
      (fun T l hl z hz => hu T l hl _ ((h T z).mp hz)) Q k hk g hg

include h in
omit [ConnectedSpace G] [T2Space G] in
theorem smooth_precompose {U : Set S} (H : D ≃ Part L A U) (hs : SmoothInCharts H p) :
    SmoothInCharts (f.trans H) p :=
  fun B x C y he => hs (reparametrize p f h B) x C y he

end

theorem scaled_patch_iff {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {a : ℂ} (ha : a ≠ 0) (s : S) (D : Parameter) (q : D.Pts → Actual ss R s) :
    actualPlots ss R s D q ↔
      actualPlots ss R s D (fun t => scalePatch ss R ha s (q t)) := by
  have h := scaled_total ha (bundles ss R s) (actualCurves R s) (hodgeGroup L) 1 (R s).M
  refine ⟨h.1 D q,fun hq => ?_⟩
  have ht := h.2.1 D (fun t => scalePatch ss R ha s (q t)) hq
  change actualPlots ss R s D
    (fun t => (scalePatch ss R ha s).symm (scalePatch ss R ha s (q t))) at ht
  simpa only [Equiv.symm_apply_apply] using ht

/-- The signed normalization has the true product derivative over the
original family. The character product used to test the derivative
can be any local holomorphic trivialization of de Rham moduli. -/
theorem normalized_product_derivative (ss : SemisimpleGroup G) :
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    FixedHodge ss R H K σ →
    FixedInjective ss R K σ →
    CharacterValues ss R c χ σ.adjoint K →
    Background ss R c χ K σ →
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧ ScalarReadout ss R σ (neg_ne_zero.mpr factor_nonzero) F ∧
        ∀ s,
          let J := (scalePatch ss R (neg_ne_zero.mpr factor_nonzero) s).trans
            ((legal s).originalMap ss (χ s) (H s))
          let _ := familyTopology ((R s).actualPlots ss)
          Topology.IsOpenEmbedding (put ss R m s) ∧
          (∀ z, F (put ss R m s z) = (J z).val) ∧
          ProductDerivative J ((R s).actualPlots ss) ((R s).projection ss) := by
  intro R c legal H Y χ K σ hh hi hv bg
  obtain ⟨m,F,_,ho,hs,_,_⟩ := normalized_marked_comparisons A genus L ss H χ K σ hh hi hv bg
  let _ := naturalTopology ss R m
  have ha := neg_ne_zero.mpr factor_nonzero
  refine ⟨m,(scaleHomeomorph ss R ha m).trans F,(hs ha).1,(hs ha).2.1,?_⟩
  intro s J _
  refine ⟨ho s,(hs ha).2.2 s,?_⟩
  have hsm := smooth_in_original ss R c legal H χ K σ hh hv bg s
  have hx := smooth_precompose A L _ _ (scaled_patch_iff ss R ha s) _ hsm
  exact hasProductDerivative J ((R s).actualPlots ss) ((R s).projection ss) genus ss
    (fun z => onOriginal_base ss R c (changesOf R c legal) H χ s (scalePatch ss R ha s z))
    hx (bg s).2.2.2.2

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
