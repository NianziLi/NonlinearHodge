import NonlinearBKNMorphism.Analysis.Vanishing.PotentialForm
import NonlinearBKNMorphism.Analysis.Vanishing.VectorBaseFrame
import NonlinearBKNMorphism.Analysis.Vanishing.Hermitian

/-!
# Maximum principle for the trace of the complex Hessian

The base metric need only be Hermitian. For an arbitrary finite-dimensional
complex model, choose local Euclidean coordinates and orthonormalize the
pullback metric. The given pointwise trace then agrees with the elliptic
operator in those coordinates, even for a discontinuous choice of the
pointwise unitary bases on the manifold.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing

open Filter Complex Bochner Coupling.Global Graphs.ComplexCoordinates
open scoped ContDiff Manifold Topology
open private tangentHermitian from NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
open private second_eq from NonlinearBKNMorphism.Analysis.Vanishing.Hermitian

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance maximumBaseSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance maximumBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "N" => Module.finrank ℂ B
local notation "EB" => EuclideanSpace ℂ (Fin (Module.finrank ℂ B))


private theorem euclideanChart (p : S) :
    ∃ c : OpenPartialHomeomorph S EB, p ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,EB) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ,EB) 𝓘(ℝ,B) ∞ c.symm c.target ∧
      ContMDiffOn 𝓘(ℂ,EB) 𝓘(ℂ,B) 1 c.symm c.target := by
  let a := chartAt B p
  let e : B ≃L[ℂ] EB := (Module.finBasis ℂ B).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv _ _).symm
  let c := a.trans e.toHomeomorph.toOpenPartialHomeomorph
  have he : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,EB) ∞ e :=
    contMDiff_iff_contDiff.mpr (e.contDiff.restrict_scalars ℝ)
  have hr : ContMDiff 𝓘(ℝ,EB) 𝓘(ℝ,B) ∞ e.symm :=
    contMDiff_iff_contDiff.mpr (e.symm.contDiff.restrict_scalars ℝ)
  have hi : ContMDiff 𝓘(ℂ,EB) 𝓘(ℂ,B) 1 e.symm := contMDiff_iff_contDiff.mpr e.symm.contDiff
  refine ⟨c, ⟨mem_chart_source B p, Set.mem_univ _⟩, ?_, ?_, ?_⟩
  · exact he.comp_contMDiffOn (contMDiffOn_chart.mono fun _ h => h.1)
  · exact contMDiffOn_chart_symm.comp hr.contMDiffOn (fun _ h => h.2)
  · exact contMDiffOn_chart_symm.comp hi.contMDiffOn (fun _ h => h.2)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {c : OpenPartialHomeomorph S F}
    (hc : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,F) ∞ c c.source)
    (hr : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,B) ∞ c.symm c.target)
    (hi : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,B) 1 c.symm c.target)

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [FiniteDimensional ℂ F] in
include hr hi in
private theorem inverseI (x : F) (hx : x ∈ c.target) (v : F) :
    D F B c.symm x (I • v) = I • (D F B c.symm x v : B) :=
  Subfibrations.complexJ_mfderiv
    ((hi.contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt one_ne_zero)
    ((hr.contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)) v

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] [FiniteDimensional ℂ F] in
include hc hr hi in
private theorem inverseLinear (x : F) (hx : x ∈ c.target) :
    ∃ L : F ≃ₗ[ℂ] B, ∀ v, L v = D F B c.symm x v := by
  let L := D F B c.symm x
  have h : Function.Bijective L := by
    have h₁ := (hr.contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
    have h₂ := (hc.contMDiffAt (c.open_source.mem_nhds
      (c.map_target hx))).mdifferentiableAt (by simp)
    refine ⟨(realD_left_inv c.symm hx h₁ h₂).injective, ?_⟩
    have h₃ := realD_left_inv c (c.map_target hx) h₂ (by rwa [c.right_inv hx])
    rw [c.right_inv hx] at h₃
    exact h₃.surjective
  let F : F →ₗ[ℂ] B :=
    { toFun := L
      map_add' := map_add L
      map_smul' := by
        intro a v
        change L (a • v) = a • L v
        have hL : L (I • v) = I • L v := inverseI hr hi x hx v
        have h₁ : a • v = a.re • v + a.im • I • v := by
          rw [← IsScalarTower.algebraMap_smul ℂ a.re, ← IsScalarTower.algebraMap_smul ℂ a.im]
          change _ = (a.re : ℂ) • v + (a.im : ℂ) • I • v
          rw [← mul_smul, ← add_smul, re_add_im]
        rw [h₁, map_add, map_smul, map_smul, hL,
          ← IsScalarTower.algebraMap_smul ℂ a.re, ← IsScalarTower.algebraMap_smul ℂ a.im]
        change (a.re : ℂ) • L v + (a.im : ℂ) • I • L v = _
        rw [← mul_smul, ← add_smul, re_add_im] }
  exact ⟨LinearEquiv.ofBijective F h, fun _ => rfl⟩

private def gram (Ω : Subfibrations.TwoForm B S) (c : OpenPartialHomeomorph S F)
    (x a b : F) : ℂ :=
  (plot Ω c.symm x ![a,I • b] : ℂ) + (plot Ω c.symm x ![a,b] : ℂ) * I

include hΩ hc hr hi in
private theorem localBasis (b : OrthonormalBasis (Fin (N)) ℂ F) :
    ∃ e : F → Module.Basis (Fin (N)) ℂ F,
      ∀ x ∈ c.target, (∀ i, ContinuousAt (fun y => e y i) x) ∧
        ∀ i j, gram Ω c x (e x i) (e x j) = if i = j then 1 else 0 := by
  let _ : FiniteDimensional ℝ F := Module.Finite.trans (R := ℝ) ℂ F
  have hs (a b : F) : ContDiffOn ℝ ∞ (fun x => gram Ω c x a b) c.target := by
    intro x hx
    have h := (regularity_plot hΩ.1 c.open_target hr).1.contDiffAt (c.open_target.mem_nhds hx)
    have ha (v : F) : ContDiffAt ℝ ∞ (fun y => (plot Ω c.symm y ![a,v] : ℂ)) x :=
      ofRealCLM.contDiff.contDiffAt.comp x
        ((ContinuousAlternatingMap.apply ℝ F ℝ ![a,v]).contDiff.contDiffAt.comp x h)
    exact ((ha (I • b)).add ((ha b).mul (contDiffAt_const (c := I)))).contDiffWithinAt
  have hg (x : F) (hx : x ∈ c.target) :
      ∃ H : Graphs.Hermitian F (ContinuousLinearMap.lsmul ℝ ℂ (E := F) I).toLinearMap,
        ∀ a b, H.form a b = gram Ω c x a b := by
    let G := tangentHermitian Ω hΩ (c.symm x)
    let L := D F B c.symm x
    have hn (v : F) (hv : v ≠ 0) : L v ≠ 0 := by
      obtain ⟨F,he⟩ := inverseLinear hc hr hi x hx
      exact (he v) ▸ (map_ne_zero_iff F F.injective).mpr hv
    refine ⟨{ form := G.form.compl₁₂ L.toLinearMap L.toLinearMap
              linear_I := ?_
              symm := fun a b => G.symm (L a) (L b)
              pos := fun a ha => G.pos _ (hn a ha) }, ?_⟩
    · intro a b
      change G.form (L a) (D F B c.symm x (I • b)) = I * G.form (L a) (L b)
      rw [inverseI hr hi x hx]
      exact G.linear_I _ _
    intro a b
    rw [gram, plot_eval, plot_eval, inverseI hr hi x hx]
    rfl
  obtain ⟨L,hL,-,hs'⟩ := HarmonicMetric.exists_unitaryGauge c.open_target (gram Ω c) hg hs
  refine ⟨fun x => b.toBasis.map (L x).symm, fun x hx => ⟨?_,?_⟩⟩
  · intro i
    exact ((hs' (x,b i) hx).comp x (contDiffAt_id.prodMk
      (contDiffAt_const (c := b i)))).continuousAt
  intro i j
  change gram Ω c x ((L x).symm (b i)) ((L x).symm (b j)) = _
  rw [← hL x hx, (L x).apply_symm_apply, (L x).apply_symm_apply]
  exact orthonormal_iff_ite.mp b.orthonormal i j


include hΩ in
private theorem contraction_at (s : S) (W : Subfibrations.TwoForm B S)
    (b : Module.Basis (Fin (N)) ℂ B)
    (hb : ∀ i j, (val Ω s ![b i, I • b j] : ℂ) + (val Ω s ![b i,b j] : ℂ) * I =
      if i = j then 1 else 0) :
    contraction (unitaryFrame Ω hΩ s) (fun a d => val W s ![a,d]) =
      contraction b (fun a d => val W s ![a,d]) := by
  classical
  let fr := Function.update (unitaryFrame Ω hΩ) s b
  have hs : fr s = b := Function.update_self _ _ _
  have he : Unitary Ω fr := by
    intro t i j
    by_cases ht : t = s
    · subst t
      rw [hs]
      let M := Graphs.Hamiltonian.bilinear (val Ω s)
      have hr' (a d) : M (b a) (I • b d) = if a = d then 1 else 0 := by
        change val Ω s ![b a, I • b d] = _
        simpa [apply_ite] using congrArg Complex.re (hb a d)
      have hi' (a d) : M (b a) (b d) = 0 := by
        change val Ω s ![b a,b d] = _
        simpa [apply_ite] using congrArg Complex.im (hb a d)
      have hj (v w : B) : M (I • v) (I • w) = M v w := hΩ.2.1 s v w
      change M (realFrame b i) (I • realFrame b j) = _
      cases i <;> cases j
      · simpa [realFrame] using hr' _ _
      · simp [realFrame, smul_smul, hi']
      · simp [realFrame, hj, hi']
      · simp only [realFrame, Sum.elim_inr, hj, hr', Sum.inr.injEq]
    rw [show fr t = unitaryFrame Ω hΩ t from Function.update_of_ne ht _ _]
    exact unitaryFrame_spec Ω hΩ t i j
  have ha : (Graphs.Hamiltonian.bilinear (val W s)).IsAlt :=
    fun v => (val W s).map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)
  rw [← hs]
  exact unitary_contraction hΩ (unitaryFrame_spec Ω hΩ) he s _ ha

/-- The Hermitian trace iΛ∂∂̄ of a scalar function. -/
def hermitianLaplacian (f : S → ℝ) (s : S) : ℝ :=
  contraction (unitaryFrame Ω hΩ s) (fun a b => (1/2 : ℝ) * val (Subfibrations.ddc B f) s ![a,b])

variable {f : S → ℝ} {W : Subfibrations.TwoForm B S}
    (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ f)
    (hW : PrimitiveOf (potentialOne (Subfibrations.complexJ B S).J f) W)

include hf hW in
theorem hermitianLaplacian_eq (s : S) :
    hermitianLaplacian hΩ f s =
      contraction (unitaryFrame Ω hΩ s) (fun a b => val W s ![a,b]) := by
  rw [primitive_ddc hW hf s]
  rfl

include hf hW hc hr hi in
private theorem localTrace (x : F) (hx : x ∈ c.target)
    (e : Module.Basis (Fin (N)) ℂ F)
    (he : ∀ i j, gram Ω c x (e i) (e j) = if i = j then 1 else 0) :
    hermitianLaplacian hΩ f (c.symm x) = laplacian (f ∘ c.symm) x e := by
  obtain ⟨L,hL⟩ := inverseLinear hc hr hi x hx
  let b := e.map L
  have hb (i j) : (val Ω (c.symm x) ![b i, I • b j] : ℂ) +
      (val Ω (c.symm x) ![b i,b j] : ℂ) * I = if i = j then 1 else 0 := by
    have g := he i j
    rw [gram,plot_eval,plot_eval,inverseI hr hi x hx] at g
    simpa only [b, Module.Basis.map_apply,hL] using g
  have hx' := ((hf _).comp x (hr.contMDiffAt (c.open_target.mem_nhds hx))).contDiffAt
  let _ : FiniteDimensional ℝ F := Module.Finite.trans (R := ℝ) ℂ F
  have hp := primitive_levi hW hf c.open_target hr (inverseI hr hi) x hx
  rw [hermitianLaplacian_eq hΩ hf hW, contraction_at hΩ _ W b hb]
  apply Finset.sum_congr rfl
  intro i _
  change val W (c.symm x) ![L (e i), I • L (e i)] = levi (f ∘ c.symm) x (e i)
  rw [hL, ← inverseI hr hi x hx, ← plot_eval, hp, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Subfibrations.levi_diag hx', levi,
    second_eq (hx'.of_le (by simp)), second_eq (hx'.of_le (by simp))]
  ring

include hf hW in
/-- Strong maximum principle with a possibly nonclosed Hermitian form.
The unitary frame is constructed independently in each Euclidean chart. -/
private theorem primitive_constant [CompactSpace S] [ConnectedSpace S]
    (h : ∀ s, 0 ≤ hermitianLaplacian hΩ f s) : ∃ a, ∀ s, f s = a := by
  apply compact_hermitian_maximum (E := EB) (n := N) hf.continuous
  intro p
  obtain ⟨c,hp,hc,hr,hi⟩ := euclideanChart (B := B) p
  obtain ⟨e,he⟩ := localBasis hΩ hc hr hi (EuclideanSpace.basisFun (Fin (N)) ℂ)
  refine ⟨c,e,hp,fun x hx => ⟨?_,(he x hx).1,?_⟩⟩
  · exact ((hf _).comp x (hr.contMDiffAt (c.open_target.mem_nhds hx))).contDiffAt.of_le (by simp)
  · rw [← localTrace hΩ hc hr hi hf hW x hx (e x) (he x hx).2]
    exact h _

include hf in
/-- The intrinsic Hermitian Laplacian has the strong maximum property
on any compact connected complex manifold. -/
theorem hermitianLaplacian_constant [CompactSpace S] [ConnectedSpace S]
    (h : ∀ s, 0 ≤ hermitianLaplacian hΩ f s) : ∃ a, ∀ s, f s = a := by
  let C : Cover (Subfibrations.complexJ B S).J B :=
    { atPoint := fun p =>
        { e := chartAt B p
          forward := fun _ hx => contMDiffOn_chart.contMDiffAt
            ((chartAt B p).open_source.mem_nhds hx)
          inverse := fun _ hx => contMDiffOn_chart_symm.contMDiffAt
            ((chartAt B p).open_target.mem_nhds hx)
          cr := fun _ hx v => Subfibrations.complexJ_mfderiv
            ((mdifferentiable_chart (I := 𝓘(ℂ,B)) p).mdifferentiableAt hx)
            ((mdifferentiable_chart (I := 𝓘(ℝ,B)) p).mdifferentiableAt hx) v }
      mem := mem_chart_source B }
  have hC : C.Smooth := fun _ => contMDiffOn_chart
  exact primitive_constant hΩ hf (potentialOne_primitive hC hf) h

/-- A constant function has zero Hermitian Laplacian. -/
theorem hermitianLaplacian_const {a : ℝ} (h : ∀ s, f s = a) (s : S) :
    hermitianLaplacian hΩ f s = 0 := by
  have he : f ∘ (chartAt B s).symm = fun _ => a := funext fun _ => h _
  unfold hermitianLaplacian contraction
  apply Finset.sum_eq_zero
  intro i _
  let v := unitaryFrame Ω hΩ s i
  change (1/2 : ℝ) * Subfibrations.levi (f ∘ (chartAt B s).symm)
    (chartAt B s s) ![v,I • v] = 0
  rw [he, Subfibrations.levi_diag contDiffAt_const]
  simp

end NonlinearBKNMorphism.Vanishing
