import NonlinearBKNMorphism.Analysis.ODE.HorizontalODEChart

/-! # Horizontal lifting in adapted bundle coordinates -/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.ProperHorizontalLift

variable {F B E H S X : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
variable (π : X → S) (γ : ℝ → S) (v : (t : ℝ) → (x : X) → ℝ →L[ℝ] TangentSpace I x)

/-- A real adapted bundle chart with a smooth horizontal splitting.
In its coordinates the horizontal lift of the path velocity is the
pair `(β', Γ β')`, where `β` is the chart expression of the path. -/
structure ConnectionChart (F B : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (q : ℝ × X) where
  total : OpenPartialHomeomorph X (B × F)
  baseChart : OpenPartialHomeomorph S B
  center : q.2 ∈ total.source
  adapted : ∀ x ∈ total.source, π x ∈ baseChart.source ∧ (total x).1 = baseChart (π x)
  inverseRegular : ∀ p ∈ total.target, MDifferentiableAt 𝓘(ℝ,B × F) I total.symm p
  pathRegular : ∀ t, γ t ∈ baseChart.source → ContDiffAt ℝ 2 (baseChart ∘ γ) t
  coefficient : B × F → B →L[ℝ] F
  regular : ∀ p ∈ total.target, ContDiffAt ℝ 1 coefficient p
  horizontal : ∀ t x, π x = γ t → x ∈ total.source →
    let d := fderiv ℝ (baseChart ∘ γ) t
    (mfderiv 𝓘(ℝ,B × F) I total.symm (total x)).comp
      (d.prod ((1 : ℝ →L[ℝ] ℝ).smulRight (coefficient (total x) (d 1)))) = v t x

variable {π γ v}

omit [CompleteSpace F] in
/-- Construct the ODE and its decoder from a horizontal splitting written
in an adapted bundle chart. All local ODE chart identities are derived. -/
def ConnectionChart.toHorizontalChart {q : ℝ × X} (C : ConnectionChart π γ v F B q)
    (hq : q ∈ pathGraph π γ) (hg : Continuous γ) : HorizontalChart π γ v F q := by
  let β : ℝ → B := C.baseChart ∘ γ
  let coord : ℝ × X → F := fun r => (C.total r.2).2
  let k : ℝ × F → B × F := fun u => (β u.1,u.2)
  let A : ℝ × F → F := fun u => C.coefficient (k u) (fderiv ℝ β u.1 1)
  let W := k ⁻¹' C.total.target ∩ (fun u : ℝ × F => γ u.1) ⁻¹' C.baseChart.source
  have haq := C.adapted q.2 C.center
  have hbq : γ q.1 ∈ C.baseChart.source := hq.2 ▸ haq.1
  have hid : k (q.1,coord q) = C.total q.2 :=
    Prod.ext ((congrArg C.baseChart hq.2).symm.trans haq.2.symm) rfl
  have hβ := C.pathRegular q.1 hbq
  have dk {u : ℝ × F} (h : DifferentiableAt ℝ β u.1) :
      HasFDerivAt k (((fderiv ℝ β u.1).comp (ContinuousLinearMap.fst ℝ ℝ F)).prod
        (ContinuousLinearMap.snd ℝ ℝ F)) u :=
    (h.hasFDerivAt.comp u (ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ ℝ F).hasFDerivAt
  have hkt : k (q.1,coord q) ∈ C.total.target := hid ▸ C.total.map_source C.center
  have hdk := dk (u := (q.1,coord q)) (hβ.differentiableAt (by decide))
  refine { coord := coord
           coordContinuous := (continuous_snd.continuousAt.comp
             ((C.total.continuousAt C.center).comp continuous_snd.continuousAt)).continuousWithinAt
           decode := C.total.symm ∘ k
           domain := W
           domain_nhds := inter_mem
             (hdk.continuousAt (C.total.open_target.mem_nhds hkt))
             ((hg.comp continuous_fst).continuousAt (C.baseChart.open_source.mem_nhds hbq))
           inverse := ?_
           base := ?_
           field := A
           smooth := ?_
           decodeRegular := ?_
           horizontal := ?_ }
  · have hs : {r : ℝ × X | r.2 ∈ C.total.source} ∈ 𝓝 q :=
      continuous_snd.continuousAt (C.total.open_source.mem_nhds C.center)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with r hr hgraph
    have eq : k (r.1,coord r) = C.total r.2 := Prod.ext ((congrArg C.baseChart hgraph.2).symm.trans (C.adapted r.2 hr).2.symm) rfl
    exact (congrArg C.total.symm eq).trans (C.total.left_inv hr)
  · intro u hu
    have h := C.adapted _ (C.total.map_target hu.1)
    apply C.baseChart.injOn h.1 hu.2
    rw [← h.2, C.total.right_inv hu.1]
    rfl
  · let p : ℝ × F := (q.1,coord q)
    have hfst : ContDiffAt ℝ 1 (Prod.fst : ℝ × F → ℝ) p := contDiffAt_fst
    have hb1 : ContDiffAt ℝ 1 β p.1 := hβ.of_le (by decide)
    have hK : ContDiffAt ℝ 1 k p := (hb1.comp p hfst).prodMk contDiffAt_snd
    have hd : ContDiffAt ℝ 1 (fderiv ℝ β) p.1 := hβ.fderiv_right (by decide)
    exact ((C.regular _ hkt).comp p hK).clm_apply
      ((hd.comp p hfst).clm_apply contDiffAt_const)
  · intro u hu
    exact (C.inverseRegular _ hu.1).comp u
      (dk ((C.pathRegular u.1 hu.2).differentiableAt (by decide))).differentiableAt.mdifferentiableAt
  · intro u hu
    have d := dk ((C.pathRegular u.1 hu.2).differentiableAt (by decide))
    have hc := (C.inverseRegular _ hu.1).hasMFDerivAt.comp u d.hasMFDerivAt
    have hs := C.total.map_target hu.1
    have h := C.adapted _ hs
    have eq : π (C.total.symm (k u)) = γ u.1 := by
      apply C.baseChart.injOn h.1 hu.2
      rw [← h.2, C.total.right_inv hu.1]
      rfl
    have formula := C.horizontal u.1 _ eq hs
    rw [C.total.right_inv hu.1] at formula
    rw [hc.mfderiv]
    exact formula

/-- Properness of a projection suffices for continuation, including when
one has only local submersion coordinates around individual points. -/
theorem complete_of_proper_connectionCharts [T2Space S] (hp : IsProperMap π)
    (hg : Continuous γ) (charts : ∀ q ∈ pathGraph π γ,
      Nonempty (ConnectionChart π γ v F B q)) (x : X) (hx : π x = γ 0) :
    LiftTo π γ v 0 1 x :=
  complete_of_proper π γ v hp hg (localExistence_of_horizontalCharts π γ v
    (fun q hq => (charts q hq).map fun C => C.toHorizontalChart hq hg)) x hx

/-- A C² base path has a complete horizontal lift for a compact-fiber
bundle with C¹ local horizontal coefficients in adapted charts. -/
theorem complete_of_connectionCharts {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space S] [LocallyCompactSpace S]
    (atlas : ∀ s : S, ∃ e : Bundle.Trivialization Y π, s ∈ e.baseSet)
    (hg : Continuous γ) (charts : ∀ q ∈ pathGraph π γ,
      Nonempty (ConnectionChart π γ v F B q)) (x : X) (hx : π x = γ 0) :
    LiftTo π γ v 0 1 x :=
  complete_of_proper_connectionCharts (isProperMap_of_compactFiber atlas) hg charts x hx

end NonlinearHodge.PaperGeometry.ProperHorizontalLift
