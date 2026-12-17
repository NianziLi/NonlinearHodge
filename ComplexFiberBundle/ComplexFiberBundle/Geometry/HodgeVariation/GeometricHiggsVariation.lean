import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsArc

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ}

variable {Q : Parameter} {γ : ℂ → Q.Pts} {t : ℂ}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {C : GeometricChart (fixed F A j.e H e)}
    {w : Q.Pts → Fiber F A j.e H e} {a : ℂ → C.D.Pts}
    {r : Q.Pts → Subtype (stablePair A j.e H e F)}
    {f : Frames Q (fun _ => P) κ Z}

/-- In any actual moving frame the full chart differential of the
quadratic invariant restricted to the plot has the expected coefficient. -/
theorem dQuadratic_in_frame (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
    (hf : familyIn (D := Q) (fun _ => A) (fun _ => j.e) H (fun y => (r y).val) f)
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    (ha : ∀ᶠ s in 𝓝 t, C.c (a s) = w (γ s))
    (i : κ) (p : Loc Q) (z : ℂ) (hp : (z,γ t) ∈ f.domain i p) :
    let h := fun s => f.coeff i p (z,γ s)
    let v := deriv (fun s => (a s).val) t
    DifferentiableAt ℂ h t ∧
      (dQuadratic (j := j) pr hc C (a t) v).val i z =
        2 * hc.chartKilling (h t) (deriv h t) := by
  let h := fun s => f.coeff i p (z,γ s)
  have hh : DifferentiableAt ℂ h t :=
    joint_arc_differentiable (hf.2.1 i p (z,γ t) hp).2 hγ
  have hq : fixed F A j.e H e Q w := ⟨r,hr,f,hf⟩
  have hd := dQuadratic_along_arc (j := j) (C := C) pr hc hq hγ ha (coefficientMap j i z)
  have hnear : ContinuousAt (fun s => (z,γ s)) t :=
    continuousAt_const.prodMk (plot_arc_continuous hγ)
  have he : (fun s => hc.chartKilling (h s) (h s)) =ᶠ[𝓝 t]
      (fun s => coefficientMap j i z (fiberQuadratic (j := j) pr hc (w (γ s)))) := by
    filter_upwards [hnear.eventually ((hf.1 i p).1.mem_nhds hp)] with s hs
    exact (fiberQuadratic_frame (j := j) pr hc _ (r (γ s)) (hr (γ s))
      (frameGerm_of_family (r := r) hf p (γ s) hs)).symm
  exact ⟨hh,(hd.congr_of_eventuallyEq he).deriv.symm.trans (chartKilling_deriv hc hh)⟩

/-- Restriction to a moving frame. This property uses no chart of the
moduli space and no candidate for the differential. -/
def IsFrameVariation (hc : ComplexSemisimple H e)
    (w : Q.Pts → Fiber F A j.e H e) (γ : ℂ → Q.Pts) (t : ℂ) (q : quadratic j) : Prop :=
  ∀ (r : Q.Pts → Subtype (stablePair A j.e H e F))
    (f : Frames Q (fun _ => P) κ Z),
    (∀ y, Quot.mk _ (r y) = (w y).val) →
    familyIn (D := Q) (fun _ => A) (fun _ => j.e) H (fun y => (r y).val) f →
    ∀ (i : κ) (p : Loc Q) (z : ℂ), (z,γ t) ∈ f.domain i p →
      let h := fun s => f.coeff i p (z,γ s)
      DifferentiableAt ℂ h t ∧ q.val i z = hc.chartKilling (h t) (deriv h t)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] in
theorem frameVariation_unique {hc : ComplexSemisimple H e}
    (hw : fixed F A j.e H e Q w) {p q : quadratic j}
    (hp : IsFrameVariation (j := j) hc w γ t p)
    (hq : IsFrameVariation (j := j) hc w γ t q) : p = q := by
  obtain ⟨r,hr,f,hf⟩ := hw
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · let x : Loc Q := (z,γ t)
    have hx : (z,γ t) ∈ f.domain i x := (hf.1 i x).2 hz
    exact (hp r f hr hf i x z hx).2.trans (hq r f hr hf i x z hx).2.symm
  · rw [p.property.1 i z hz,q.property.1 i z hz]

/-- The mixed term gives a holomorphic quadratic differential for each
plot direction, independently of the representative, frame and arc with
the given coordinate velocity. Its half-integral is the derivative. -/
theorem family_quadratic_variation (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (C : GeometricChart (fixed F A j.e H e)) (w : Q.Pts → Fiber F A j.e H e)
    (hq : fixed F A j.e H e Q w)
    (a : ℂ → C.D.Pts) (ha : ∀ᶠ s in 𝓝 t, C.c (a s) = w (γ s))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) :
    let v := deriv (fun s => (a s).val) t
    DifferentiableAt ℂ (fun s => (a s).val) t ∧
    ∃! q : quadratic j,
      IsFrameVariation (j := j) hc w γ t q ∧
      dQuadratic (j := j) pr hc C (a t) v = (2 : ℂ) • q ∧
      ∀ ξ : RealTangent j,
        HasDerivAt (fun s => fiberHamiltonian pr hc ξ (w (γ s)))
          ((1/2 : ℂ) * functional ξ q) t ∧
        fderiv ℂ (chartPull C (fiberHamiltonian pr hc ξ)) (a t).val v =
          (1/2 : ℂ) * functional ξ q := by
  let v := deriv (fun s => (a s).val) t
  let d := dQuadratic (j := j) pr hc C (a t) v
  let q := (1/2 : ℂ) • d
  have he : d = (2 : ℂ) • q := by
    unfold q
    rw [smul_smul,show (2 : ℂ) * (1/2) = 1 by norm_num,one_smul]
  have hq₀ : IsFrameVariation (j := j) hc w γ t q := by
    intro r f hr hf i p z hp
    obtain ⟨hd,heq⟩ := dQuadratic_in_frame (j := j) (C := C) (a := a) (r := r) (w := w)
      pr hc hr hf hγ ha i p z hp
    refine ⟨hd,?_⟩
    change (1/2 : ℂ) * d.val i z = _
    unfold d v
    rw [heq]
    ring
  refine ⟨plot_coordinate_diff (fixed_stable F A j.e H e) hq (C := C) hγ ha,q,⟨hq₀,he,?_⟩,?_⟩
  · intro ξ
    have h : quarterIntegral ξ d = (1/2 : ℂ) * functional ξ q := by
      change (1/4 : ℂ) * functional ξ d = _
      rw [he,map_smul,smul_eq_mul]
      ring
    refine ⟨?_, (dHamiltonian_apply (j := j) pr hc C (a t) ξ v).trans h⟩
    rw [← h]
    exact dQuadratic_along_arc (j := j) (C := C) pr hc hq hγ ha (quarterIntegral ξ)
  · intro q' hq'
    exact frameVariation_unique (j := j) (hc := hc) hq hq'.1 hq₀

/-- A single mixed quadratic differential works simultaneously in every
representing family, every moving frame, and every quotient chart through
the central point. Local chart coordinates are obtained from descent. -/
theorem geometric_family_derivative (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Q.Pts → Fiber F A j.e H e)
    (hw : fixed F A j.e H e Q w)
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    (hx : Good F A j.e H e (w (γ t))) :
    ∃! q : quadratic j, IsFrameVariation (j := j) hc w γ t q ∧
      (∀ ξ : RealTangent j,
        HasDerivAt (fun s => fiberHamiltonian pr hc ξ (w (γ s)))
          ((1/2 : ℂ) * functional ξ q) t) ∧
      ∀ B : GeometricChart (fixed F A j.e H e), w (γ t) ∈ Set.range B.c →
        (∃ b : ℂ → B.D.Pts, ∀ᶠ s in 𝓝 t, B.c (b s) = w (γ s)) ∧
        ∀ b : ℂ → B.D.Pts, (∀ᶠ s in 𝓝 t, B.c (b s) = w (γ s)) →
          let v := deriv (fun s => (b s).val) t
          DifferentiableAt ℂ (fun s => (b s).val) t ∧
          dQuadratic (j := j) pr hc B (b t) v = (2 : ℂ) • q ∧
          ∀ ξ : RealTangent j,
            fderiv ℂ (chartPull B (fiberHamiltonian pr hc ξ)) (b t).val v =
              (1/2 : ℂ) * functional ξ q := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨a,ha,_⟩ := plot_chart_arc (fixed_stable F A j.e H e) hw C hγ hC
  obtain ⟨q,⟨hq,_,hd⟩,_⟩ :=
    (family_quadratic_variation (j := j) pr hc C w hw a ha hγ).2
  refine ⟨q,⟨hq,fun ξ => (hd ξ).1,?_⟩,fun q' hq' =>
    frameVariation_unique (j := j) (hc := hc) hw hq'.1 hq⟩
  intro B hB
  obtain ⟨b,hb,_⟩ := plot_chart_arc (fixed_stable F A j.e H e) hw B hγ hB
  refine ⟨⟨b,hb⟩,?_⟩
  intro d hd'
  obtain ⟨h₁,q',⟨hq',h₂,h₃⟩,_⟩ :=
    family_quadratic_variation (j := j) pr hc B w hw d hd' hγ
  have he := frameVariation_unique (j := j) (hc := hc) hw
    (show IsFrameVariation (j := j) hc w γ t q' from hq')
    (show IsFrameVariation (j := j) hc w γ t q from hq)
  subst q'
  exact ⟨h₁,h₂,fun ξ => (h₃ ξ).2⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
