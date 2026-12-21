import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolFlowCoordinates
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CompactHolomorphicFlow
import NonlinearBKNMorphism.Geometry.KahlerFibrations.NormalizedPrimitiveNaturality
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.CompactTangentSamples

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι} {om : Forms n Y}

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [BorelSpace Y]

local notation "E" => Coord n

/-- Every preferred manifold chart has a Borel extension as a patch.
This permits direct comparison of the two representations of a field. -/
private lemma preferred (x : Y) :
    ∃ c : Patch n Y, c.dom = (chartAt E x).target ∧
      ∀ z ∈ c.dom, c.param z = (chartAt E x).symm z := by
  classical
  let e := chartAt (Coord n) x
  let p : Coord n → Y := fun z => if z ∈ e.target then e.symm z else x
  have hp {z : Coord n} (hz : z ∈ e.target) : p z = e.symm z := ite_eq_left hz
  have hm : Measurable p := by
    apply measurable_of_isOpen
    intro S hS
    have ho : IsOpen (e.target ∩ e.symm ⁻¹' S) := by
      refine isOpen_iff_mem_nhds.mpr ?_
      intro z hz
      exact inter_mem (e.open_target.mem_nhds hz.1)
        (e.symm.continuousAt hz.1 (hS.mem_nhds hz.2))
    by_cases hx : x ∈ S
    · have he : p ⁻¹' S = (e.target ∩ e.symm ⁻¹' S) ∪ e.targetᶜ := by
        ext z
        by_cases hz : z ∈ e.target <;> simp [p,hz,hx]
      rw [he]
      exact ho.measurableSet.union e.open_target.measurableSet.compl
    · have he : p ⁻¹' S = e.target ∩ e.symm ⁻¹' S := by
        ext z
        by_cases hz : z ∈ e.target <;> simp [p,hz,hx]
      rw [he]
      exact ho.measurableSet
  have him : p '' e.target = e.source := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hp hz]
      exact e.map_target hz
    · intro hy
      exact ⟨e y,e.map_source hy,(hp (e.map_source hy)).trans (e.left_inv hy)⟩
  have hhol (z : Coord n) (hz : z ∈ e.target) :
      MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) p z := by
    have h : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e.symm z := by
      exact (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) x).mdifferentiableAt_symm hz
    apply h.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact hp hw
  have hc : Measurable (complexify (n := n)) :=
    (realAxes n).continuous.measurable
  let c : Patch n Y :=
    { dom := e.target
      param := p
      openDom := e.open_target
      openImage := by rw [him]; exact e.open_source
      meas := hm.comp hc
      hol := hhol
      inverse := by
        refine ⟨e, ?_⟩
        intro z hz
        rw [hp hz]
        refine ⟨e.right_inv hz, ?_⟩
        exact (mdifferentiable_chart (I := 𝓘(ℂ, Coord n)) x).mdifferentiableAt
          (e.map_target hz) }
  exact ⟨c,rfl,fun _ h => hp h⟩

omit [MeasurableSpace Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [BorelSpace Y] in
private lemma chart_origin (a : Y) :
    origin E a ∈ (chartAt E a).target := (chartAt E a).map_source (mem_chart_source _ _)

omit [IsManifold 𝓘(ℂ,E) ∞ Y] [BorelSpace Y] in
private lemma center_value {c : Patch n Y} {a : Y}
    (he : c.dom = (chartAt E a).target)
    (hp : ∀ z ∈ c.dom, c.param z = (chartAt E a).symm z)
    (Z : Y → E) {x : Coord n} (hx : x ∈ c.dom) :
    fderiv ℂ (reader c ∘ (chartAt E (c.param x)).symm)
      (origin E (c.param x)) (Z (c.param x)) = atFrame E a x Z := by
  let y := c.param x
  have hy : y ∈ (chartAt E a).source := by
    rw [show y = (chartAt E a).symm x from hp x hx]
    exact (chartAt E a).map_target (he ▸ hx)
  have hq : (reader c ∘ (chartAt E y).symm) =ᶠ[𝓝 (origin E y)]
      (fun z => chartAt E a ((chartAt E y).symm z)) := by
    filter_upwards [(back_limit E (mem_chart_source E y)).eventually
      ((chartAt E a).open_source.eventually_mem hy)] with z hz
    let w := (chartAt E y).symm z
    have hw : chartAt E a w ∈ c.dom := by rw [he]; exact (chartAt E a).map_source hz
    have hw' : c.param (chartAt E a w) = w :=
      (hp _ hw).trans ((chartAt E a).left_inv hz)
    exact (congrArg (reader c) hw'.symm).trans (read_param_c c hw)
  change fderiv ℂ (reader c ∘ (chartAt E y).symm) (origin E y) (Z y) = _
  rw [hq.fderiv_eq]
  change frame E a y (Z y) = frame E a ((chartAt E a).symm x) (Z ((chartAt E a).symm x))
  rw [show y = (chartAt E a).symm x from hp x hx]

/-- A compatible holomorphic family of patch coefficients represents
one and only one global holomorphic tangent field. -/
theorem field_of_patches (V : Patch n Y → E → E) (hl : PoissonFieldLaw V)
    (hs : ∀ c, ContDiffOn ℂ ∞ (V c) c.dom) :
    ∃! Z : holFields E Y, ∀ c x, x ∈ c.dom → patchField Z c x = V c x := by
  choose p hd hp using preferred (n := n) (Y := Y)
  let Z := fun y => V (p y) (origin E y)
  have hz (c : Patch n Y) (x : E) (hx : x ∈ c.dom) :
      fderiv ℂ (reader c ∘ (chartAt E (c.param x)).symm)
        (origin E (c.param x)) (Z (c.param x)) = V c x := by
    let y := c.param x
    let g := reader c ∘ (chartAt E y).symm
    have ho : origin E y ∈ (p y).dom := by rw [hd]; exact chart_origin y
    have hm : y ∈ chartSet c := ⟨x,hx,rfl⟩
    have he : g (origin E y) = x := by
      rw [show g (origin E y) = reader c ((chartAt E y).symm (origin E y)) from rfl,
        back_origin]
      exact read_param_c c hx
    have hq : DifferentiableAt ℂ g (origin E y) := by
      have h := (readSpec c hm).2.2
      have h' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (reader c)
          ((chartAt E y).symm (origin E y)) := by rw [back_origin]; exact h
      exact mdifferentiableAt_iff_differentiableAt.mp
        (h'.comp _ ((mdifferentiable_chart (I := 𝓘(ℂ,E)) y).mdifferentiableAt_symm
          (chart_origin y)))
    have hh : ∀ᶠ w in 𝓝 (origin E y), (p y).param w = c.param (g w) := by
      filter_upwards [(p y).openDom.mem_nhds ho,
        (back_limit E (mem_chart_source E y)).eventually (c.openImage.eventually_mem hm)]
        with w hw hw'
      exact (hp y _ hw).trans (readSpec c hw').2.1.symm
    have hu := hl (p y) c _ g ho (he.symm ▸ hx) hq hh
    rw [(hq.hasFDerivAt.restrictScalars ℝ).fderiv,he] at hu
    exact hu
  have hZ : Z ∈ holFields E Y := by
    intro a
    have ha : origin E a ∈ (p a).dom := by rw [hd]; exact chart_origin a
    apply ((hs (p a)).contDiffAt ((p a).openDom.mem_nhds ha)).congr_of_eventuallyEq
    filter_upwards [(p a).openDom.mem_nhds ha] with x hx
    exact (center_value (hd a) (hp a) Z hx).symm.trans (hz _ _ hx)
  refine ⟨⟨Z,hZ⟩,hz,?_⟩
  intro W hw
  apply Subtype.ext
  funext a
  have ha : origin E a ∈ (p a).dom := by rw [hd]; exact chart_origin a
  exact (atFrame_origin E a W.val).symm.trans
    ((center_value (hd a) (hp a) W.val ha).symm.trans (hw _ _ ha))

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem fields_finite [CompactSpace Y] : FiniteDimensional ℝ (holFields E Y) := by
  have h : ComplexAtlas E Y := by
    intro a b x ha hb
    have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a).symm (chartAt E a x) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt E a).open_target.mem_nhds ((chartAt E a).map_source ha))
    have h₂ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E b)
        ((chartAt E a).symm (chartAt E a x)) := by
      rw [(chartAt E a).left_inv ha]
      exact contMDiffOn_chart.contMDiffAt ((chartAt E b).open_source.mem_nhds hb)
    exact contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)
  have : FiniteDimensional ℂ (holFields E Y) := (finiteHolomorphicTangent h).1
  exact FiniteDimensional.trans ℝ ℂ _

theorem patch_ext {Z W : holFields E Y}
    (he : ∀ c x, x ∈ c.dom → patchField Z c x = patchField W c x) : Z = W := by
  apply Subtype.ext
  funext a
  obtain ⟨p,hd,hp⟩ := preferred (n := n) a
  have ha : origin E a ∈ p.dom := by rw [hd]; exact chart_origin a
  rw [← atFrame_origin E a Z.val,← atFrame_origin E a W.val,
    ← center_value hd hp Z.val ha,← center_value hd hp W.val ha]
  exact he p _ ha

omit [IsManifold 𝓘(ℂ,E) ∞ Y] [BorelSpace Y] in
lemma patch_add (Z W : holFields E Y) (c : Patch n Y) (x : E) :
    patchField (Z+W) c x = patchField Z c x + patchField W c x := by
  unfold patchField
  exact map_add _ _ _

omit [IsManifold 𝓘(ℂ,E) ∞ Y] [BorelSpace Y] in
lemma patch_smul (r : ℝ) (Z : holFields E Y) (c : Patch n Y) (x : E) :
    patchField (r • Z) c x = r • patchField Z c x := by
  unfold patchField
  exact map_smul ((fderiv ℂ (reader c ∘ (chartAt E (c.param x)).symm)
    (origin E (c.param x))).restrictScalars ℝ) r (Z.val (c.param x))

variable [CompactSpace Y] [T2Space Y]

private theorem moved_field (k : Bihol n Y) (Z : holFields E Y) :
    ∃! W : holFields E Y, ∀ c x, x ∈ c.dom →
      patchField W c x = patchField Z (move k c) x := by
  obtain ⟨F,hF⟩ := compactHolomorphicFlow Z
  rw [← hF]
  apply field_of_patches (V := fun c => F.W (move k c))
  · intro c d x g hx hg hd he
    exact field_law F (move k c) (move k d) x g hx hg hd
      (he.mono fun z hz => congrArg k.e hz)
  · exact fun c => F.hol (move k c)

/-- Pullback of fields by a biholomorphism. In the moving chart the
differential of the inverse map is the coordinate identity. -/
def pullField (k : Bihol n Y) : holFields E Y →ₗ[ℝ] holFields E Y where
  toFun Z := (moved_field k Z).choose
  map_add' Z W := by
    apply patch_ext
    intro c x hx
    rw [(moved_field k (Z+W)).choose_spec.1 c x hx,patch_add,patch_add,
      (moved_field k Z).choose_spec.1 c x hx,(moved_field k W).choose_spec.1 c x hx]
  map_smul' r Z := by
    apply patch_ext
    intro c x hx
    rw [RingHom.id_apply,(moved_field k (r • Z)).choose_spec.1 c x hx,patch_smul,patch_smul,
      (moved_field k Z).choose_spec.1 c x hx]

theorem pullField_patch (k : Bihol n Y) (Z : holFields E Y) (c : Patch n Y)
    (x : E) (hx : x ∈ c.dom) :
    patchField (pullField k Z) c x = patchField Z (move k c) x :=
  (moved_field k Z).choose_spec.1 c x hx

/-- Inverse adjoint action at the level of genuine flows. No
differentiable choice of the lift to the line bundle is needed. -/
theorem conjugate_velocity (k : Bihol n Y) (Z : holFields E Y) {F : HolFlow n Y}
    (hF : ∀ c x, x ∈ c.dom → F.W c x = patchField Z c x)
    (c : Patch n Y) (x : E) (hx : x ∈ c.dom) :
    HasDerivAt (fun t => reader c (k.e.symm ((F.φ t).e (k.e (c.param x)))))
      (patchField (pullField k Z) c x) 0 := by
  rw [pullField_patch k Z c x hx,← hF (move k c) x hx]
  refine (motion_derivative F (move k c) hx).congr_of_eventuallyEq ?_
  filter_upwards [motion_near F (move k c) hx] with t ht
  let y := (F.φ t).e (k.e (c.param x))
  have hu := readSpec (move k c) ht
  let z := reader (move k c) y
  have h : k.e (c.param z) = y := hu.2.1
  have h' : k.e.symm y = c.param z := (congrArg k.e.symm h.symm).trans (k.e.symm_apply_apply _)
  change reader c (k.e.symm y) = z
  rw [h']
  exact read_param_c c hu.1

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
end
