import ComplexFiberBundle.Algebra.InvariantTheory.HitchinTracePolynomial
import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinDeterminantGroup

/-! # Trace coordinates on the regular surface orbit slice -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Mat" => Matrix ι ι ℂ

/-- A finite list of trace functions on matrix tuples. -/
def matrixTraceCoordinates {k : ℕ} (word : Fin k → FreeMonoid J)
    (u : J → Mat) : Fin k → ℂ :=
  fun i => Matrix.trace (matrixWordValue u (word i))

omit [Nonempty ι] in
theorem contDiff_matrixTraceCoordinates [Fintype J] {k : ℕ} (word : Fin k → FreeMonoid J) :
    ContDiff ℝ ∞ (matrixTraceCoordinates (ι := ι) word) := by
  have value (w : FreeMonoid J) : ContDiff ℝ ∞ (fun u : J → Mat => matrixWordValue u w) := by
    induction w using FreeMonoid.inductionOn with
    | one => simpa only [map_one] using (contDiff_const : ContDiff ℝ ∞ (fun _ : J → Mat => (1 : Mat)))
    | of j =>
        simpa only [matrixWordValue_of] using!
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => Mat) j).contDiff
    | mul a b ha hb => simpa only [map_mul] using ha.mul hb
  let tr : Mat →L[ℝ] ℂ := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  rw [contDiff_pi]
  intro i
  exact tr.contDiff.comp (value (word i))

section ExponentialCoordinates

variable {g : ℕ} {L : Submodule ℝ (Matrix ι ι ℂ)}

/-- Decode an exponential generator tuple in the ambient matrix algebra. -/
def exponentialMatrixTuple (u : Fin g × Bool → Mat) (z : Fin g × Bool → L) :
    Fin g × Bool → Mat :=
  fun j => NormedSpace.exp ((z j : L) : Mat) * u j

omit [Nonempty ι] in
theorem contDiff_exponentialMatrixTuple (u : Fin g × Bool → Mat) :
    ContDiff ℝ ∞ (exponentialMatrixTuple (L := L) u) := by
  rw [contDiff_pi]
  intro j
  let p := L.subtypeL.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g × Bool => L) j)
  have h : ContDiff ℝ ∞ (NormedSpace.exp : Mat → Mat) :=
    contDiff_iff_contDiffAt.mpr fun z => (NormedSpace.exp_analytic (𝕂 := ℝ) z).contDiffAt
  exact (h.comp p.contDiff).mul contDiff_const

omit [Nonempty ι] in
theorem hasDerivAt_exponentialMatrixTuple (u : Fin g × Bool → Mat)
    {path : ℝ → Fin g × Bool → L} {v : Fin g × Bool → L}
    (atZero : path 0 = 0) (dPath : HasDerivAt path v 0) (j : Fin g × Bool) :
    HasDerivAt (fun t => exponentialMatrixTuple u (path t) j) ((v j).val * u j) 0 := by
  let p := L.subtypeL.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g × Bool => L) j)
  have dp := p.hasFDerivAt.comp_hasDerivAt 0 dPath
  have point : (0 : Mat) = p (path 0) := by rw [atZero,map_zero]
  have de := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Mat)).comp_hasDerivAt_of_eq 0 dp point
  exact de.mul_const (u j)

end ExponentialCoordinates

section ProjectedCoordinates

variable {Q X Y : Type*} [TopologicalSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- An injective differential of a finite list of observables gives
a chart by a linear projection. In this chart the observable image
is a smooth graph over the projected coordinates. -/
private theorem projectedInvariantChart
    {U : Set X} {V : Set Q} (e : U ≃ₜ V)
    (openU : IsOpen U) (openV : IsOpen V) (zeroU : (0 : X) ∈ U)
    (F : Q → Y) (f : X → Y) (agrees : ∀ x : U, F (e x : Q) = f x)
    (smooth : ContDiffAt ℝ ∞ f 0) {D : X →L[ℝ] Y}
    (derivative : HasFDerivAt f D 0) (injective : Function.Injective D) :
    ∃ p : Y →L[ℝ] X, ∃ c : OpenPartialHomeomorph Q X,
      ((e ⟨0,zeroU⟩ : V) : Q) ∈ c.source ∧
      (∀ q ∈ c.source, c q = p (F q)) ∧
      ∃ graph : X → Y,
        ContDiffAt ℝ ∞ graph (c (e ⟨0,zeroU⟩ : Q)) ∧
        ∀ y ∈ c.target, F (c.symm y) = graph y := by
  obtain ⟨pLin,hp⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  let p : Y →L[ℝ] X := pLin.toContinuousLinearMap
  have hComp : p.comp D = ContinuousLinearMap.id ℝ X :=
    ContinuousLinearMap.ext fun x => DFunLike.congr_fun hp x
  have sm : ContDiffAt ℝ ∞ (p ∘ f) 0 := p.contDiff.contDiffAt.comp 0 smooth
  let identity := ContinuousLinearEquiv.refl ℝ X
  have dProj : HasFDerivAt (p ∘ f) (identity : X →L[ℝ] X) 0 := by
    simpa only [hComp] using! p.hasFDerivAt.comp 0 derivative
  let projected := sm.toOpenPartialHomeomorph (p ∘ f) dProj (by simp)
  have zeroSource : (0 : X) ∈ projected.source := sm.mem_toOpenPartialHomeomorph_source dProj (by simp)
  have hx : Nonempty U := ⟨⟨0,zeroU⟩⟩
  have hy : Nonempty V := ⟨e ⟨0,zeroU⟩⟩
  let subU := (⟨U,openU⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe hx
  let subV := (⟨V,openV⟩ : TopologicalSpace.Opens Q).openPartialHomeomorphSubtypeCoe hy
  let c₀ := (subV.symm.trans e.symm.toOpenPartialHomeomorph).trans subU
  have c₀source : c₀.source = V := by
    simp [c₀,subU,subV,OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph]
  have subVinv (q : V) : subV.symm (q : Q) = q := by
    apply subV.left_inv
    simp [subV]
  have c₀apply (q : V) : c₀ q = (e.symm q : X) := by
    change (e.symm (subV.symm (q : Q)) : X) = _
    rw [subVinv]
  let q₀ : Q := (e ⟨0,zeroU⟩ : V)
  have q₀source : q₀ ∈ c₀.source := c₀source.symm ▸ (e ⟨0,zeroU⟩).property
  have q₀image : c₀ q₀ = 0 := by rw [c₀apply (e ⟨0,zeroU⟩),e.symm_apply_apply]
  let c := c₀.trans projected
  have coord (q : Q) (hq : q ∈ c₀.source) : F q = f (c₀ q) := by
    let y : V := ⟨q,c₀source ▸ hq⟩
    calc
      F q = F (e (e.symm y) : Q) := congrArg F (congrArg Subtype.val (e.apply_symm_apply y)).symm
      _ = f (e.symm y) := agrees _
      _ = f (c₀ q) := congrArg f (c₀apply y).symm
  have q₀member : q₀ ∈ c.source := by
    change q₀ ∈ c₀.source ∧ c₀ q₀ ∈ projected.source
    exact ⟨q₀source,q₀image.symm ▸ zeroSource⟩
  refine ⟨p,c,q₀member,?_,f ∘ projected.symm,?_,?_⟩
  · intro q hq
    change p (f (c₀ q)) = p (F q)
    rw [coord q hq.1]
  · have hInv : ContDiffAt ℝ ∞ projected.symm (p (f 0)) := sm.to_localInverse dProj (by simp)
    have point : projected.symm (p (f 0)) = 0 := sm.localInverse_apply_image dProj (by simp)
    change ContDiffAt ℝ ∞ (f ∘ projected.symm) (p (f (c₀ q₀)))
    rw [q₀image]
    exact (point.symm ▸ smooth).comp _ hInv
  · intro y hy
    have mem := c.map_target hy
    have inner : c₀ (c.symm y) = projected.symm y := by
      have hr : projected (c₀ (c.symm y)) = y := c.right_inv hy
      have hc : c₀ (c.symm y) ∈ projected.source := mem.2
      exact (projected.left_inv hc).symm.trans (congrArg projected.symm hr)
    rw [coord _ mem.1,inner]
    rfl

end ProjectedCoordinates

/-- Along a continuous curve in a trace chart, stationarity of the
chart coordinates is equivalent to stationarity of the full trace
vector. -/
theorem projectedTraceChart_stationary_iff
    {Q X Y : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : OpenPartialHomeomorph Q X) (p : Y →L[ℝ] X) (F : Q → Y) (graph : X → Y)
    (forward : ∀ q ∈ c.source, c q = p (F q))
    (backward : ∀ y ∈ c.target, F (c.symm y) = graph y)
    {curve : ℝ → Q} {t : ℝ} (continuous : ContinuousAt curve t)
    (inChart : curve t ∈ c.source) (smoothGraph : DifferentiableAt ℝ graph (c (curve t))) :
    HasDerivAt (c ∘ curve) 0 t ↔ HasDerivAt (F ∘ curve) 0 t := by
  have near : ∀ᶠ s in 𝓝 t, curve s ∈ c.source :=
    continuous.eventually (c.open_source.mem_nhds inChart)
  constructor
  · intro h
    have de := smoothGraph.hasFDerivAt.comp_hasDerivAt t h
    have eq : F ∘ curve =ᶠ[𝓝 t] graph ∘ c ∘ curve := near.mono fun s hs => by
      change F (curve s) = graph (c (curve s))
      rw [← backward _ (c.map_source hs),c.left_inv hs]
    have zero : HasDerivAt (graph ∘ c ∘ curve) 0 t := by simpa only [map_zero] using de
    exact zero.congr_of_eventuallyEq eq
  · intro h
    have de := p.hasFDerivAt.comp_hasDerivAt t h
    simpa only [map_zero] using! de.congr_of_eventuallyEq (near.mono fun s hs => forward _ hs)

section Slice

set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {g : ℕ} {L : Submodule ℝ (Matrix ι ι ℂ)}
local notation "H" => determinantOneMatrixUnits ι

set_option maxHeartbeats 1400000 in
/-- A finite collection of trace words is immersive on an exponential
section of the irreducible determinant-one surface representation
space. The condition on the Lie algebra identifies traceless
infinitesimal conjugators with elements of the group Lie algebra. -/
theorem exists_injective_traceSlice_derivative
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ a : H, ∀ v : L, matrixAdjoint a.val v.val ∈ L)
    (traceless_mem : ∀ a : Mat, Matrix.trace a = 0 → a ∈ L)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {T : U →L[ℝ] (Fin g × Bool → L)}
    (P : HitchinSlice.SolutionProduct (𝕜 := ℝ) ∞
      (conjugationInGeneratorChart chart ρ) (surfaceSolution ρ) 0 T)
    (irreducible : ∀ R : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ R → ((ρ (PresentedGroup.of j)).val : Mat).mulVec v ∈ R) → R = ⊥ ∨ R = ⊤) :
    let u : Fin g × Bool → Mat := fun j => (ρ (PresentedGroup.of j)).val
    ∃ k : ℕ, ∃ word : Fin k → FreeMonoid (Fin g × Bool), ∃ D : U →L[ℝ] (Fin k → ℂ),
      let traces : U → Fin k → ℂ := matrixTraceCoordinates word ∘ exponentialMatrixTuple u ∘ P.sectionMap
      ContDiffAt ℝ ∞ traces 0 ∧ HasFDerivAt traces D 0 ∧ Function.Injective D ∧
      ∀ v : Fin g × Bool → Mat,
        (∀ i, traceWordDifferential u (word i) v = 0) ↔
          ∀ w, traceWordDifferential u w v = 0 := by
  let u : Fin g × Bool → Mat := fun j => (ρ (PresentedGroup.of j)).val
  obtain ⟨k,word,hTest⟩ := exists_finite_traceWordDifferentials u
  let traces : U → Fin k → ℂ := matrixTraceCoordinates word ∘ exponentialMatrixTuple u ∘ P.sectionMap
  have smooth : ContDiffAt ℝ ∞ traces 0 :=
    (contDiff_matrixTraceCoordinates word).contDiffAt.comp 0
      ((contDiff_exponentialMatrixTuple u).contDiffAt.comp 0 P.section_smooth)
  let D := fderiv ℝ traces 0
  have dTr : HasFDerivAt traces D 0 := (smooth.differentiableAt (by simp)).hasFDerivAt
  refine ⟨k,word,D,smooth,dTr,LinearMap.ker_eq_bot.mp ?_,hTest⟩
  apply le_antisymm _ bot_le
  intro v hv
  change D v = 0 at hv
  change v = 0
  let line : ℝ → U := fun t => t • v
  have lineAt : line 0 = 0 := zero_smul _ _
  have dline : HasDerivAt line v 0 := by
    simpa only [line,id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  let path := P.sectionMap ∘ line
  have pathAt : path 0 = 0 := by simp [path,lineAt,P.section_at]
  have dpath : HasDerivAt path (T v) 0 :=
    P.section_derivative.comp_hasDerivAt_of_eq 0 dline lineAt.symm
  let matrices := exponentialMatrixTuple u ∘ path
  have matAt : matrices 0 = u := by
    funext j
    simp [matrices,pathAt,exponentialMatrixTuple]
  let dMat : Fin g × Bool → Mat := fun j => (T v j).val * u j
  have dm (j : Fin g × Bool) : HasDerivAt (fun t => matrices t j) (dMat j) 0 :=
    hasDerivAt_exponentialMatrixTuple u pathAt dpath j
  have stationary : HasDerivAt (traces ∘ line) 0 0 := by
    simpa only [hv] using dTr.comp_hasDerivAt_of_eq 0 dline lineAt.symm
  have hword (i : Fin k) : traceWordDifferential u (word i) dMat = 0 := by
    have derivative := hasDerivAt_matrixWordTrace matrices dMat 0 dm (word i)
    rw [matAt] at derivative
    let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℂ) i
    have zero := p.hasFDerivAt.comp_hasDerivAt 0 stationary
    exact derivative.unique (by simpa only [map_zero] using! zero)
  have all : ∀ w, Matrix.trace (matrixWordVariation u dMat w) = 0 := (hTest dMat).mp hword
  obtain ⟨q,hq,comm⟩ := (traceWordVariation_zero_iff_traceless_commutator u dMat
    (matrixWordValue_span_eq_top_of_irreducible u irreducible)).mp all
  let z : L := ⟨q,traceless_mem q hq⟩
  have orbit : T v = (surfaceOrbitCLM H L inv ρ z).val := by
    funext j
    apply Subtype.ext
    let a := (ρ (PresentedGroup.of j)).val
    have eq : (T v j).val * (a : Mat) = q * (a : Mat) - (a : Mat) * q := comm j
    have h := congrArg (fun b : Mat => b * (↑a⁻¹ : Mat)) eq
    change ((T v j).val * (a : Mat)) * (↑a⁻¹ : Mat) =
      (q * (a : Mat) - (a : Mat) * q) * (↑a⁻¹ : Mat) at h
    have cancel : (a : Mat) * (↑a⁻¹ : Mat) = 1 := congrArg Units.val (mul_inv_cancel a)
    rw [sub_mul,mul_assoc ((T v j).val),mul_assoc q,cancel,mul_one,mul_one] at h
    rw [surfaceOrbitCLM_apply,Submodule.coe_sub,matrixAdjointOn_val,matrixAdjoint_apply]
    exact h
  have param : ∀ᶠ t in 𝓝 (0 : ℝ),
      surfaceSolution ρ (path t) ∧ P.coordinates (path t) = (0,line t) := by
    have near : Tendsto (fun t => ((0 : L),line t)) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_const_nhds.prodMk_nhds (lineAt ▸ dline.continuousAt)
    have nearPath : Tendsto path (𝓝 0) (𝓝 0) := pathAt ▸ dpath.continuousAt
    filter_upwards [near.eventually P.parametrizes,
      nearPath.eventually (eventually_conjugationInGeneratorChart_zero chart ρ)] with t ht he
    change surfaceSolution ρ (conjugationInGeneratorChart chart ρ (0,path t)) ∧
      P.coordinates (conjugationInGeneratorChart chart ρ (0,path t)) = (0,line t) at ht
    rwa [he] at ht
  have zero := (stationary_slice_iff P
    (eventually_conjugationInGeneratorChart_zero chart ρ).self_of_nhds
    (hasFDerivAt_conjugationInGeneratorChart chart ρ inv) pathAt dpath
    (param.mono fun _ ht => ht.1)).mpr ⟨z,orbit⟩
  have same : line =ᶠ[𝓝 (0 : ℝ)] fun t => (P.coordinates (path t)).2 :=
    param.mono fun t ht => (congrArg Prod.snd ht.2).symm
  exact (dline.congr_of_eventuallyEq same.symm).unique zero

set_option maxHeartbeats 1600000 in
/-- The local orbit quotient of an irreducible determinant-one
surface representation admits coordinates given by real-linear
combinations of word traces. In these coordinates the chosen traces
are a smooth graph. The exponential chart and invariant form are
the inputs for the smooth slice upstairs. -/
theorem irreducibleDeterminantOne_exists_traceOrbitChart_of_chart
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ a : H, ∀ v : L, matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    (traceless_mem : ∀ a : Mat, Matrix.trace a = 0 → a ∈ L)
    (pairing : L ≃ₗ[ℝ] Module.Dual ℝ L)
    (preserves : ∀ a x y, pairing (matrixAdjointOn H L inv a x)
      (matrixAdjointOn H L inv a y) = pairing x y)
    (irreducible : ∀ R : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ R → ((ρ (PresentedGroup.of j)).val : Mat).mulVec v ∈ R) → R = ⊥ ∨ R = ⊤) :
    let K := (surfaceRelationCLM H L inv ρ).ker
    let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
    let x : Q := HitchinSlice.orbitMk (representedSurfacePoint ρ)
    ∃ S : Submodule ℝ K, ∃ k : ℕ, ∃ word : Fin k → FreeMonoid (Fin g × Bool),
      ∃ p : (Fin k → ℂ) →L[ℝ] S, ∃ c : OpenPartialHomeomorph Q S,
        let traces (q : Q) (i : Fin k) := representedSurface_traceWord H (word i) q
        x ∈ c.source ∧ (∀ q ∈ c.source, c q = p (traces q)) ∧
          (∀ v : Fin g × Bool → Mat,
            let u : Fin g × Bool → Mat := fun j => (ρ (PresentedGroup.of j)).val
            (∀ i, traceWordDifferential u (word i) v = 0) ↔
              ∀ w, traceWordDifferential u w v = 0) ∧
          ∃ graph : S → Fin k → ℂ, ContDiffAt ℝ ∞ graph (c x) ∧
            ∀ y ∈ c.target, traces (c.symm y) = graph y := by
  let G := H
  let Q := MulAction.orbitRel.Quotient G (RepresentedSurface g G)
  let x : Q := HitchinSlice.orbitMk (representedSurfacePoint ρ)
  let u : Fin g × Bool → Mat := fun j => (ρ (PresentedGroup.of j)).val
  have finite := irreducibleDeterminantOne_finite_centralizer (representedSurfacePoint ρ) irreducible
  have centralizer := infinitesimalCentralizer_eq_zero_of_finite ρ inv expMem finite
  have near := irreducibleDeterminantOne_orbitTransportersNearIdentity (representedSurfacePoint ρ) irreducible
  obtain ⟨S,⟨P⟩⟩ := surfaceRepresentation_solutionProduct chart ρ inv expMem pairing preserves centralizer
  obtain ⟨k,word,D,sm,dTr,inj,test⟩ := exists_injective_traceSlice_derivative chart ρ inv traceless_mem P irreducible
  obtain ⟨U,V,openU,zeroU,openV,_,solved,e,hSection,_⟩ :=
    representedSurface_orbitChart_of_product_with_section chart ρ inv expMem P near
  let F (q : Q) (i : Fin k) := representedSurface_traceWord H (word i) q
  let f := matrixTraceCoordinates word ∘ exponentialMatrixTuple u ∘ P.sectionMap
  have agrees (s : U) : F (e s : Q) = f s := by
    rw [hSection]
    funext i
    change representedSurface_traceWord H (word i) _ = _
    rw [representedSurface_traceWord_orbitMk]
    rfl
  have base : (e ⟨0,zeroU⟩ : Q) = x := by
    rw [hSection]
    apply congrArg (HitchinSlice.orbitMk (G := H))
    apply Subtype.ext
    funext j
    change representedExponential expMem (P.sectionMap 0 j) * ρ (PresentedGroup.of j) =
      ρ (PresentedGroup.of j)
    rw [P.section_at]
    have zero : representedExponential expMem (0 : L) = 1 := Subtype.ext exponentialUnit_zero
    change representedExponential expMem (0 : L) * ρ (PresentedGroup.of j) = _
    rw [zero,one_mul]
  obtain ⟨p,c,source,apply,graph,smooth,values⟩ :=
    projectedInvariantChart e openU openV zeroU F f agrees sm dTr inj
  rw [base] at source smooth
  exact ⟨S,k,word,p,c,source,apply,test,graph,smooth,values⟩

end Slice

section DeterminantOne

set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

local notation "H" => determinantOneMatrixUnits ι
local notation "L" => tracelessMatrixLie (ι := ι)

set_option maxHeartbeats 1600000 in
/-- For irreducible determinant-one surface representations, the
actual conjugation quotient has a smooth trace chart with the
concrete traceless Lie model and trace pairing. -/
theorem irreducibleDeterminantOne_exists_traceOrbitChart {g : ℕ}
    (ρ : Weil.SurfaceGroup g →* H)
    (irreducible : ∀ R : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ R → ((ρ (PresentedGroup.of j)).val : Mat).mulVec v ∈ R) → R = ⊥ ∨ R = ⊤) :
    let K := (surfaceRelationCLM H L matrixAdjoint_mem_traceless ρ).ker
    let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
    let x : Q := HitchinSlice.orbitMk (representedSurfacePoint ρ)
    ∃ S : Submodule ℝ K, ∃ k : ℕ, ∃ word : Fin k → FreeMonoid (Fin g × Bool),
      ∃ p : (Fin k → ℂ) →L[ℝ] S, ∃ c : OpenPartialHomeomorph Q S,
        let traces (q : Q) (i : Fin k) := representedSurface_traceWord H (word i) q
        x ∈ c.source ∧ (∀ q ∈ c.source, c q = p (traces q)) ∧
          (∀ v : Fin g × Bool → Mat,
            let u : Fin g × Bool → Mat := fun j => (ρ (PresentedGroup.of j)).val
            (∀ i, traceWordDifferential u (word i) v = 0) ↔
              ∀ w, traceWordDifferential u w v = 0) ∧
          ∃ graph : S → Fin k → ℂ, ContDiffAt ℝ ∞ graph (c x) ∧
            ∀ y ∈ c.target, traces (c.symm y) = graph y :=
  irreducibleDeterminantOne_exists_traceOrbitChart_of_chart determinantOne_exponentialChart
    ρ matrixAdjoint_mem_traceless exponentialUnit_mem_determinantOne
    (fun _ h => h) tracelessTracePairing tracelessTracePairing_preserves irreducible

set_option maxHeartbeats 1600000 in
/-- In the trace chart of the actual determinant-one conjugation
quotient, stationarity of a differentiable representation family is
equivalent to an infinitesimal conjugation by a traceless matrix. -/
theorem irreducibleDeterminantOne_traceOrbitChart_stationary_iff {g : ℕ}
    (family : ℝ → Weil.SurfaceGroup g →* H) (d : Fin g × Bool → Mat)
    (derivative : ∀ j, HasDerivAt (fun t => ((family t (PresentedGroup.of j)).val : Mat)) (d j) 0)
    (irreducible : ∀ R : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ R → ((family 0 (PresentedGroup.of j)).val : Mat).mulVec v ∈ R) →
        R = ⊥ ∨ R = ⊤) :
    let K := (surfaceRelationCLM H L matrixAdjoint_mem_traceless (family 0)).ker
    let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
    let orbit (t : ℝ) : Q := HitchinSlice.orbitMk (representedSurfacePoint (family t))
    ∃ S : Submodule ℝ K, ∃ c : OpenPartialHomeomorph Q S, orbit 0 ∈ c.source ∧
      (HasDerivAt (c ∘ orbit) 0 0 ↔
        ∃ a : Mat, Matrix.trace a = 0 ∧ ∀ j, d j =
          a * ((family 0 (PresentedGroup.of j)).val : Mat) - ((family 0 (PresentedGroup.of j)).val : Mat) * a) := by
  let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
  let orbit (t : ℝ) : Q := HitchinSlice.orbitMk (representedSurfacePoint (family t))
  let values (t : ℝ) (j : Fin g × Bool) : Mat := (family t (PresentedGroup.of j)).val
  obtain ⟨S,k,word,p,c,origin,hForward,hTest,graph,hSmooth,hBack⟩ :=
    irreducibleDeterminantOne_exists_traceOrbitChart (family 0) irreducible
  let F (q : Q) (i : Fin k) := representedSurface_traceWord H (word i) q
  have continuous : ContinuousAt orbit 0 := by
    apply HitchinSlice.continuous_orbitMk.continuousAt.comp
    unfold ContinuousAt
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun j => ?_)
    change Tendsto (fun t => family t (PresentedGroup.of j)) (𝓝 0) (𝓝 (family 0 (PresentedGroup.of j)))
    refine tendsto_subtype_rng.2 ?_
    change ContinuousAt (fun t => (family t (PresentedGroup.of j)).val) 0
    exact Units.isOpenEmbedding_val.isEmbedding.isInducing.continuousAt_iff.mpr (derivative j).continuousAt
  letI : NormedSpace ℝ L := Submodule.normedSpace L
  letI : NormedSpace ℝ (Fin g × Bool → L) := inferInstance
  letI : NormedSpace ℝ ((surfaceRelationCLM H L matrixAdjoint_mem_traceless (family 0)).ker) :=
    Submodule.normedSpace _
  letI : NormedSpace ℝ S := Submodule.normedSpace S
  refine ⟨S,c,origin,?_⟩
  rw [projectedTraceChart_stationary_iff c p F graph hForward hBack continuous origin
    (hSmooth.differentiableAt (by simp))]
  have finite : HasDerivAt (F ∘ orbit) 0 0 ↔ ∀ i, traceWordDifferential (values 0) (word i) d = 0 := by
    rw [hasDerivAt_pi]
    apply forall_congr'
    intro i
    have h := hasDerivAt_matrixWordTrace values d 0 derivative (word i)
    change HasDerivAt (fun t => Matrix.trace (matrixWordValue (values t) (word i))) 0 0 ↔ _
    exact ⟨h.unique,fun eq => eq ▸ h⟩
  exact finite.trans ((hTest d).trans
    (traceWordVariation_zero_iff_traceless_commutator (values 0) d
      (matrixWordValue_span_eq_top_of_irreducible (values 0) irreducible)))

end DeterminantOne

namespace MatrixConnectionAtlas.FixedFrameFamily

open CategoryTheory

universe u

variable {ν I M : Type u} [Fintype ν] [DecidableEq ν] [Nonempty ν]
  [TopologicalSpace M] [PathConnectedSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {cover : TransportCover I M} {connections : ℝ → MatrixConnectionAtlas E cover (Matrix ν ν ℂ)}

local notation "Mtx" => Matrix ν ν ℂ
local notation "FG" => FundamentalGroupoid M
local notation "H" => determinantOneMatrixUnits ν
local notation "L" => tracelessMatrixLie (ι := ν)

/-- Regard based flat monodromy with determinant one as an actual
surface representation in the determinant-one matrix group. -/
def determinantOneSurfaceMonodromy {g : ℕ} {b : FG}
    (presentation : End b ≃* Weil.SurfaceGroup g)
    (detOne : ∀ t (f : End b), ((connections t).transport f.asHom : Mtx).det = 1)
    (t : ℝ) : Weil.SurfaceGroup g →* H :=
  let based : End b →* H :=
    { toFun f := ⟨(connections t).transport f.asHom, Units.ext (detOne t f)⟩
      map_one' := Subtype.ext ((connections t).transport_id b)
      map_mul' f h := Subtype.ext ((connections t).transport_comp h.asHom f.asHom) }
  based.comp presentation.symm.toMonoidHom

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- For an irreducible determinant-one flat connection family, the
derivative in the actual trace chart vanishes exactly when the
transport variation is an infinitesimal gauge on the fundamental
groupoid with traceless base value. -/
theorem determinantOneMonodromy_traceOrbitChart_stationary_iff
    (data : FixedFrameFamily connections) {g : ℕ} {b : FG}
    (presentation : End b ≃* Weil.SurfaceGroup g)
    (detOne : ∀ t (f : End b), ((connections t).transport f.asHom : Mtx).det = 1)
    (irreducible : ∀ R : Submodule ℂ (ν → ℂ),
      (∀ j v, v ∈ R → ((connections 0).transport (surfaceLoops presentation j).asHom : Mtx).mulVec v ∈ R) →
        R = ⊥ ∨ R = ⊤) :
    let family := determinantOneSurfaceMonodromy (connections := connections) presentation detOne
    let K := (surfaceRelationCLM H L matrixAdjoint_mem_traceless (family 0)).ker
    let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
    let orbit (t : ℝ) : Q := HitchinSlice.orbitMk (representedSurfacePoint (family t))
    ∃ S : Submodule ℝ K, ∃ c : OpenPartialHomeomorph Q S, orbit 0 ∈ c.source ∧
      (HasDerivAt (c ∘ orbit) 0 0 ↔
        ∃ q : Mtx, Matrix.trace q = 0 ∧
          ∃! z : FG → Mtx, z b = q ∧
            ∀ {x y : FG} (f : x ⟶ y), data.transportVariation.variation f =
              z y * (data.transportVariation.transport f : Mtx) -
                (data.transportVariation.transport f : Mtx) * z x) := by
  let family := determinantOneSurfaceMonodromy (connections := connections) presentation detOne
  let d := fun j => data.transportVariation.variation (surfaceLoops presentation j).asHom
  have derivative (j : Fin g × Bool) :
      HasDerivAt (fun t => ((family t (PresentedGroup.of j)).val : Mtx)) (d j) 0 :=
    MatrixConnectionAtlas.hasDerivAt_transportVariation connections data.differentiableFrame
      data.differentiableChange (surfaceLoops presentation j).asHom
  obtain ⟨S,c,origin,stationary⟩ :=
    irreducibleDeterminantOne_traceOrbitChart_stationary_iff family d derivative irreducible
  refine ⟨S,c,origin,stationary.trans ?_⟩
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [← data.transportVariation.existsUnique_gauge_iff_fundamentalGenerators
    b q (range (surfaceLoops presentation)) (surfaceLoops_generate presentation)]
  constructor
  · intro h f hf
    obtain ⟨j,hj⟩ := hf
    rw [← hj]
    exact h j
  · intro h j
    exact h _ (mem_range_self j)

end MatrixConnectionAtlas.FixedFrameFamily

end NonlinearHodge.PaperGeometry.RelativeHolonomy
