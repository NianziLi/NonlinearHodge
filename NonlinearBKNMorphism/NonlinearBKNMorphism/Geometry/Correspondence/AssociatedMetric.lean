import NonlinearBKNMorphism.Geometry.Correspondence.AssociatedFactors
import NonlinearBKNMorphism.Geometry.Correspondence.ThurstonMetric
import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric

/-!
# Geometry of a compact reduction

The normalized coupling form of a compact reduction determines the
fiberwise metric. We also recover smoothness of the horizontal
distribution from the local forms of the connection. The Hamiltonian
equation and nondegeneracy recover the action coefficients from the
smooth fiber form and moment, so no extra regularity of the lift is
assumed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.ReductionFrames

open Coupling Sections Coupling.Global Coupling.Associated Coupling.Associated.HamiltonianAction
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

section Local

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L] {C : L → L → L} (F : FiberFrame L E C)

/-- The bundle map sending a symplectic form to contraction in its first entry. -/
private def contract : TwoForm E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := by
  let f : TwoForm E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := bilinear
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro a b h
    exact two_ext fun v w => congrArg (fun m => m v w) h
  let _ : FiniteDimensional ℝ (TwoForm E) :=
    FiniteDimensional.of_injective (V₂ := E →ₗ[ℝ] E →ₗ[ℝ] ℝ) f hi
  let g : TwoForm E →ₗ[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    { toFun := fun a =>
        (LinearMap.toContinuousLinearMap.toLinearMap.comp (f a)).toContinuousLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) («E» := TwoForm E)
    (F' := E →L[ℝ] E →L[ℝ] ℝ) g

private theorem nonsingular (x : E) (hx : x ∈ F.U) :
    (contract (F.W x)).IsInvertible := by
  have hi : Function.Injective (contract (F.W x)) :=
    fun a b h => F.nonsingular _ hx a b fun v => DFunLike.congr_fun h v
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq]
    simp
  exact ⟨(LinearEquiv.ofBijective (contract (F.W x)).toLinearMap ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv,
    rfl⟩

theorem smooth_action (x : E) (hx : x ∈ F.U) (hs : ContDiffAt ℝ ∞ F.W x) :
    ContDiffAt ℝ ∞ F.τ x := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let f : TwoForm E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := contract
  let g : (E →L[ℝ] L →L[ℝ] ℝ) →L[ℝ] L →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ E L ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hc : ContDiffAt ℝ ∞ (fun y => contract (F.W y)) x :=
    (show ContDiff ℝ ∞ f from ContinuousLinearMap.contDiff _).contDiffAt.comp x hs
  have hd : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ F.m y).flip) x :=
    (show ContDiff ℝ ∞ g from ContinuousLinearMap.contDiff _).contDiffAt.comp x
      ((F.mreg _ hx).fderiv_right (m := ∞) (by simp))
  apply (((nonsingular F x hx).contDiffAt_map_inverse.comp x hc).clm_comp hd.neg).congr_of_eventuallyEq
  filter_upwards [F.uopen.eventually_mem hx] with y hy
  apply ContinuousLinearMap.ext
  intro a
  symm
  apply (nonsingular F y hy).inverse_apply_eq.mpr
  apply ContinuousLinearMap.ext
  intro v
  change -(fderiv ℝ F.m y v a) = F.W y ![F.τ y a,v]
  have h := F.hamiltonian y hy a v
  rw [fderiv_clm_apply ((F.mreg _ hy).differentiableAt (by simp))
    (differentiableAt_const a)] at h
  simpa using congrArg Neg.neg h

end Local

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {G K P₀ Q₀ Z : Type*} [Group K] [Group G] [MulAction K P₀] [MulAction G Q₀]
  [MulAction K Y] [MulAction G Y] [TopologicalSpace K]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [ContinuousSMul K Y] [FiniteDimensional ℝ Z]
  {T : Coupling.Associated.Bundle K Z Y V G P₀ Q₀ S X (B × V) B}
  (c : Chart.Cover T)

local notation "A" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "TX" => TangentBundle IX X
local notation "TT" => TangentBundle IX (B × V)

section Connection

private def project (i : Chart T) (t : TT) : TT :=
  ⟨t.1, (show A from t.2) - i.F.horizontal i.M t.2.1 t.1⟩

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ B]
    [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ, B) 1 S]
    [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ, V) ∞ Y] in
private theorem project_smooth (i : Chart T) {x : X} (hx : x ∈ i.c.source) (v : A) :
    ContMDiffAt (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (project i) (⟨i.c x,v⟩ : TT) := by
  let t : TT := ⟨i.c x,v⟩
  have hv : ContMDiffAt (ModelWithCorners.prod IX IX) IX ∞
      (fun q : TT => (show A from q.2)) t := by
    simpa only [trivializationAt_model_space_apply] using!
      (Bundle.contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (I := ModelWithCorners.prod IX IX)
        (x := t) (n := ∞))).2
  have hl : ContDiffAt ℝ ∞ (fun p : A × A =>
      p.2 - i.F.horizontal i.M p.2.1 p.1) (i.c x,v) := by
    have hu := smooth_action i.F _ (i.valid x hx) (i.reg x hx)
    exact contDiffAt_snd.sub ((contDiffAt_fst.comp (i.c x,v) contDiffAt_snd).prodMk
      ((hu.comp (i.c x,v) (contDiffAt_snd.comp (i.c x,v) contDiffAt_fst)).clm_apply
        (((i.conn x hx).comp (i.c x,v) (contDiffAt_fst.comp (i.c x,v) contDiffAt_fst)).clm_apply
          (contDiffAt_fst.comp (i.c x,v) contDiffAt_snd))))
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨Bundle.contMDiffAt_proj _,?_⟩
  simp only [trivializationAt_model_space_apply]
  have hm : ContMDiffAt 𝓘(ℝ,A × A) IX ∞
      (fun p : A × A => p.2 - i.F.horizontal i.M p.2.1 p.1) (i.c x,v) :=
    contMDiffAt_iff_contDiffAt.mpr hl
  have h₂ := hm.comp t ((Bundle.contMDiffAt_proj _).prodMk_space hv)
  exact h₂

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ, B) 1 S]
    [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ, V) ∞ Y] in
private theorem project_value (i : Chart T) {x : X} (hx : x ∈ i.c.source) (v : A) :
    D A A i.c x (v - T.lift x (D A B T.f x v)) =
      D A A i.c x v - i.F.horizontal i.M (D A A i.c x v).1 (i.c x) := by
  rw [map_sub,i.horizontal x hx,i.first x hx]

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ B]
    [T2Space X] [SecondCountableTopology X]
    [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ, B) 1 S]
    [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ, V) ∞ Y] in
include c in
/-- The projector represented in a reduction chart by subtracting
the horizontal lift of the first component is smooth. -/
theorem smooth_projector :
    ContMDiff (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (fun t : TX => (⟨t.1,(show A from t.2) - T.lift t.1 (D A B T.f t.1 t.2)⟩ : TX)) := by
  intro t
  let i := c.atPoint t.1
  have hi : t.1 ∈ i.c.source := c.mem t.1
  have hf := i.smooth.contMDiffAt (i.c.open_source.mem_nhds hi)
  have hg := i.invSmooth.contMDiffAt (i.c.open_target.mem_nhds (i.c.map_source hi))
  have h₁ := hf.contMDiffAt_tangentMap (X := t) (m := ∞) (by simp)
  have h₂ := (project_smooth i hi (D A A i.c t.1 t.2)).comp t h₁
  apply ((hg.contMDiffAt_tangentMap (X := project i ⟨i.c t.1,D A A i.c t.1 t.2⟩)
    (m := ∞) (by simp)).comp t h₂).congr_of_eventuallyEq
  have hπ : ContinuousAt (fun u : TX => u.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  filter_upwards [hπ.eventually (i.c.open_source.eventually_mem hi)] with u hu
  have he : i.c.symm ∘ i.c =ᶠ[𝓝 u.1] id :=
    (i.c.open_source.eventually_mem hu).mono fun _ hy => i.c.left_inv hy
  have ha := he.mfderiv_eq (I := IX) (I' := IX)
  rw [mfderiv_comp u.1
    ((i.invSmooth.contMDiffAt (i.c.open_target.mem_nhds (i.c.map_source hu))).mdifferentiableAt
      (by simp))
    ((i.smooth.contMDiffAt (i.c.open_source.mem_nhds hu)).mdifferentiableAt (by simp)),
    mfderiv_id] at ha
  let w : A := (show A from u.2) - T.lift u.1 (D A B T.f u.1 u.2)
  have hv : D A A i.c.symm (i.c u.1) (D A A i.c u.1 w) = w := DFunLike.congr_fun ha w
  exact congrArg₂ (fun (x : X) (v : A) => (⟨x,v⟩ : TX)) (i.c.left_inv hu).symm
    (hv.symm.trans (congrArg (D A A i.c.symm (i.c u.1)) (project_value i hu u.2)))

/-- The splitting of the given reduction is a smooth connection on the
original projection. -/
def connection (hbase : T.f = P.f) : RealConnection B V P.f where
  smoothProjection := P.smooth
  lift x := (T.lift x).toLinearMap
  right x b := by rw [← hbase]; exact T.split x b
  smooth := by
    have he : bundleD (B := B) (V := V) P.f = bundleD (B := B) (V := V) T.f := by rw [hbase]
    rw [he]
    exact smooth_projector c

end Connection

/-- Compatibility of the bundle and reduction charts with the complex
structures. The metric data refer only to the model fiber. -/
structure FiberModel (P : ComplexFiberBundleOver B V X S Y) (c : Chart.Cover T) where
  hbase : T.f = P.f
  J : Y → V →ₗ[ℝ] V
  hol : ∀ x (v : verticalSpace B V P.f x),
    D A V (c.atPoint x).fiber x (P.J x v).val =
      J ((c.atPoint x).fiber x) (D A V (c.atPoint x).fiber x v.val)
  invariant : ∀ y v w, T.M.form y (J y v) (J y w) = T.M.form y v w
  positive : ∀ y v, v ≠ 0 → 0 < T.M.form y v (J y v)

namespace FiberModel

variable {c} (M : FiberModel P c)

abbrev H : RealConnection B V P.f := connection c M.hbase

local notation "JX" => Thurston.split M.H
local notation "IB" => (LinearMap.restrictScalars ℝ (Complex.I • (LinearMap.id : B →ₗ[ℂ] B)))

section
omit [FiniteDimensional ℝ B]

theorem projection (x : X) (v : A) :
    D A B T.f x (Chart.Cover.modelJ (JX) x v) = IB (D A B T.f x v) := by
  rw [M.hbase]
  exact (inducedJ P M.H).base x v

theorem on_fiber (x : X) (v : A) (hv : D A B T.f x v = 0) :
    D A V (c.atPoint x).fiber x (Chart.Cover.modelJ (JX) x v) =
      M.J ((c.atPoint x).fiber x) (D A V (c.atPoint x).fiber x v) := by
  rw [M.hbase] at hv
  let w : verticalSpace B V P.f x := ⟨v,hv⟩
  change D A V (c.atPoint x).fiber x ((inducedJ P M.H).J x w.val) = _
  rw [(inducedJ P M.H).vertical]
  exact M.hol x w

include M

theorem vertical (x : X) (v w : verticalSpace B V P.f x) :
    val c.form x ![v.val,w.val] = T.M.form ((c.atPoint x).fiber x)
      (D A V (c.atPoint x).fiber x v.val) (D A V (c.atPoint x).fiber x w.val) :=
  c.vertical (c.atPoint x) (c.mem x) _ _
    (by rw [M.hbase]; exact v.property) (by rw [M.hbase]; exact w.property)

theorem vertical_positive (x : X) (v : verticalSpace B V P.f x) (hv : v ≠ 0) :
    0 < val c.form x ![v.val,(P.J x v).val] := by
  have h := c.positive (JX) IB M.J M.projection M.on_fiber M.positive x v.val
    (by rw [M.hbase]; exact v.property) (fun he => hv (Subtype.ext he))
  change 0 < val c.form x ![v.val,(inducedJ P M.H).J x v.val] at h
  rw [(inducedJ P M.H).vertical] at h
  exact h

theorem vertical_type (x : X) (v w : verticalSpace B V P.f x) :
    val c.form x ![(P.J x v).val,(P.J x w).val] = val c.form x ![v.val,w.val] := by
  rw [M.vertical, M.vertical,M.hol,M.hol,M.invariant]

end

/-- Restrict the normalized form. Smoothness is in every smooth
trivialization and the fiberwise exterior derivative vanishes. -/
def metric : FiberwiseKahlerMetric P :=
  let _ := realBaseSmooth B S
  Subfibrations.RestrictedMetric.fiberMetric P c.form c.smooth c.closed
    M.vertical_type M.vertical_positive

theorem realizes : Realizes c M.metric M.H where
  projection := M.hbase
  connection _ _ := rfl
  metric := M.vertical

theorem inducing : Bochner.Induces M.metric M.H (fun x => bilinear (val c.form x)) :=
  induces c M.realizes

theorem preserves : PreservesFiberForm M.metric M.H := by
  let _ := realBaseSmooth B S
  exact Subfibrations.RestrictedMetric.preserves_of_closed P c.form c.smooth c.closed M.inducing

omit [FiniteDimensional ℝ B] in
/-- Type of the associated coupling form. The principal curvature need
only have type (1,1) modulo the ineffective part of the action. -/
theorem type_eleven
    (hF : ∀ a b, fields K P₀ Z Y V (T.curv (Complex.I • a) (Complex.I • b)) =
      fields K P₀ Z Y V (T.curv a b)) : Subfibrations.TypeEleven (JX) c.form := by
  exact c.type_eleven (JX) IB M.J M.projection
    (fun x b => splitJ_lift P M.H x b) M.on_fiber M.invariant hF

/-- Source metric for morphisms from the associated bundle. -/
def source [CompactSpace X] {η : Subfibrations.TwoForm B S}
    (hF : ∀ a b, fields K P₀ Z Y V (T.curv (Complex.I • a) (Complex.I • b)) =
      fields K P₀ Z Y V (T.curv a b))
    (b : Subfibrations.Hermitian (Bochner.baseComplex B S) η) (d : Subfibrations.ClosedTwo η) :
    Thurston.Metric M.H :=
  Thurston.metric M.inducing c.smooth c.closed (M.type_eleven hF) b d

end FiberModel

end NonlinearBKNMorphism.Graphs.Hamiltonian.ReductionFrames

