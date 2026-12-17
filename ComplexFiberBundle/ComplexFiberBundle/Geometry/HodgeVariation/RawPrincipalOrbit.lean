import ComplexFiberBundle.Geometry.HodgeVariation.RawHiggsPatch

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw

set_option maxHeartbeats 2400000

variable {P E S G ι κ η Z B F : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}

/-- Continuity of a fixed left translation follows already from the
principal action and the inverse product chart over a single point. -/
private theorem left_continuous (pr : Principal A D H) {s : S} (C : PrincipalPatch A D H s)
    (g t : G) : ContinuousAt (fun u => g * u) t := by
  let p := A.R g (C.σ s)
  have hv : A.π (A.R t p) ∈ C.V := by
    have h : A.R t p = A.R (g*t) (C.σ s) := pr.act g t _
    rw [h,← (A.fibers (C.σ s) _).mpr ⟨g*t,rfl⟩,C.projects s C.mem]
    exact C.mem
  have he : (fun u => g * u) = C.ρ ∘ (fun u => A.R u p) := by
    funext u
    change g * u = C.ρ (A.R u (A.R g (C.σ s)))
    rw [pr.act,C.inverse s C.mem]
  rw [he]
  have cr : ContinuousAt (fun u => A.R u p) t :=
    pr.joint.continuousAt.comp (f := fun u => (u,p)) (continuousAt_id.prodMk_nhds continuousAt_const)
  exact (C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds hv)).comp (f := fun u => A.R u p) cr

private theorem left_chart_diff (hc : ComplexSemisimple H e) {j l : η} {g t : G}
    (ht : t ∈ (H.c j).source) (hl : g * t ∈ (H.c l).source) :
    DifferentiableAt ℝ (fun v => H.c l (g * (H.c j).symm v)) (H.c j t) := by
  obtain ⟨k,hk⟩ := H.cover g
  have hm := hc.mult k j l (H.c k g) (H.c j t)
    ((H.c k).map_source hk) ((H.c j).map_source ht) (by rwa [(H.c k).left_inv hk,(H.c j).left_inv ht])
  have hd := (hm.restrictScalars ℝ).comp (f := fun z : Z => (H.c k g,z)) (H.c j t)
    ((differentiableAt_const _).prodMk differentiableAt_id)
  simpa only [Function.comp_def,(H.c k).left_inv hk] using hd

/-- Differentiate the group orbit through p by writing p as a fixed
right translate of the smooth section in a principal product chart. -/
private theorem orbit_in_real_chart (hg : ComplexSemisimple H e) (h : Principal A D H)
    {p : P} {i : ι} (hi : p ∈ (A.c i).source) :
    DifferentiableAt ℝ (fun z => A.c i (A.R ((H.c e).symm z) p)) (H.c e 1) := by
  obtain ⟨T⟩ := h.patches (A.π p)
  obtain ⟨l,hl⟩ := D.cover (A.π p)
  obtain ⟨j,hj⟩ := H.cover (T.ρ p)
  have he := hg.identityChart
  let L := fun v => H.c j (T.ρ p * (H.c e).symm v)
  have hd : DifferentiableAt ℝ L (H.c e 1) :=
    left_chart_diff hg he (by rwa [mul_one])
  have hq : L (H.c e 1) = H.c j (T.ρ p) := by
    simp only [L,(H.c e).left_inv he,mul_one]
  have hu := (T.smooth l j i (D.c l (A.π p)) (H.c j (T.ρ p))
    ((D.c l).map_source hl) ((H.c j).map_source hj)
    (by rw [(D.c l).left_inv hl]; exact T.mem)
    (by rwa [(D.c l).left_inv hl,(H.c j).left_inv hj,T.trivial p T.mem])).differentiableAt (by simp)
  rw [← hq] at hu
  apply (hu.comp (f := fun z => (D.c l (A.π p),L z)) (H.c e 1)
    ((differentiableAt_const _).prodMk hd)).congr_of_eventuallyEq
  have cr : ContinuousAt (fun z => T.ρ p * (H.c e).symm z) (H.c e 1) :=
    (left_continuous h T _ _).comp ((H.c e).symm.continuousAt ((H.c e).map_source he))
  have hw : T.ρ p * (H.c e).symm (H.c e 1) ∈ (H.c j).source := by
    simpa only [(H.c e).left_inv he,mul_one] using hj
  filter_upwards [cr.eventually ((H.c j).open_source.eventually_mem hw)] with q hq'
  simp only [Function.comp_apply,L,(H.c j).left_inv hq',(D.c l).left_inv hl,← h.act,
    T.trivial p T.mem]

/-- Fiber coordinate of the principal orbit in the submersion chart. -/
def orbit (A : Atlas P E S G ι) (H : Charts G Z η) (e : η) (i : ι)
    (C : Patch B F E Z) (b : B) (p : P) (z : Z) :=
  (C.c (b,A.c i (A.R ((H.c e).symm z) p))).2

theorem fderiv_orbit (hg : ComplexSemisimple H e) (h : Principal A D H)
    (C : Patch B F E Z) (b : B) (p : P) (i : ι)
    (hi : p ∈ (A.c i).source) (hc : (b,A.c i p) ∈ C.c.source) (w : Z) :
    fderiv ℝ (orbit A H e i C b p) (H.c e 1) w =
      (fderiv ℝ C.c (b,A.c i p) (0,infinitesimal A H e i p w)).2 := by
  let r := fun z => A.c i (A.R ((H.c e).symm z) p)
  have hr : r (H.c e 1) = A.c i p := by
    simp only [r,(H.c e).left_inv hg.identityChart,h.unit]
  have hd : DifferentiableAt ℝ r (H.c e 1) := orbit_in_real_chart hg h hi
  have dc : DifferentiableAt ℝ C.c (b,r (H.c e 1)) := by
    rw [hr]
    exact (C.smooth.contDiffAt (C.c.open_source.mem_nhds hc)).differentiableAt (by simp)
  have hh := dc.hasFDerivAt.comp (f := fun z => (b,r z)) (H.c e 1)
    ((hasFDerivAt_const (𝕜 := ℝ) b (H.c e 1)).prodMk hd.hasFDerivAt)
  rw [show fderiv ℝ (orbit A H e i C b p) (H.c e 1) = _ from hh.snd.fderiv,hr]
  rfl

/-- Horizontality of the form in submersion coordinates passes to its
real coordinate representative on every fundamental vector. -/
theorem horizontal (hg : ComplexSemisimple H e) (h : Principal A D H)
    (C : Patch B F E Z) (b : B) (p : P) (i : ι)
    (hi : p ∈ (A.c i).source) (hc : (b,A.c i p) ∈ C.c.source)
    (hh : ∀ w, C.a (C.c (b,A.c i p)) (fderiv ℝ (orbit A H e i C b p) (H.c e 1) w) = 0)
    (w : Z) : C.Φ (b,A.c i p) (infinitesimal A H e i p w) = 0 := by
  rw [C.Φ_apply,← fderiv_orbit hg h C b p i hi hc]
  exact hh w

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
