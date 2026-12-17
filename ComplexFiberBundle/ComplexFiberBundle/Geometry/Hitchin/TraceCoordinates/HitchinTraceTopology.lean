import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinMatrixNormalization

/-! # Converging trace data and conjugation quotients -/

noncomputable section

open Filter Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Mat" => Matrix ι ι ℂ
local notation "Bilin" => Mat →L[ℂ] (Mat →L[ℂ] Mat)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- The trace table of a reference word basis suffices to choose
convergent conjugate representatives. For a finite set of generators
this hypothesis uses finitely many trace words. -/
theorem exists_tendsto_conjugateTuple_of_tendsto_wordTraceData
    {K X : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {l : Filter X} (points : X → J → Mat) (base : J → Mat)
    (b : Module.Basis K ℂ Mat) (word : K → FreeMonoid J)
    (words : ∀ j, b j = matrixWordValue base (word j))
    (dataLim : Tendsto (fun s => wordTraceData word (points s)) l
      (𝓝 (wordTraceData word base))) :
    ∃ representatives : X → J → Mat, Tendsto representatives l (𝓝 base) ∧
      ∀ᶠ s in l, ∃ a : Matˣ, ∀ j, points s j =
        (a : Mat) * representatives s j * (↑a⁻¹ : Mat) := by
  let data (v : J → Mat) := wordTraceData word v
  change Tendsto (fun s => data (points s)) l (𝓝 (data base)) at dataLim
  have gramEq : (data base).1.1 = wordTraceGram b := by
    change wordTraceGram (matrixWordValue base ∘ word) = _
    rw [show (matrixWordValue base ∘ word) = (b : K → Mat) from funext fun j => (words j).symm]
  have nz : (data base).1.1.det ≠ 0 := by rw [gramEq]; exact wordTraceGram_det_ne_zero b
  have tableLim : Tendsto (fun s => (data (points s)).1) l (𝓝 (data base).1) :=
    continuous_fst.continuousAt.tendsto.comp dataLim
  have gramLim : Tendsto (fun s => (data (points s)).1.1) l (𝓝 (data base).1.1) :=
    continuous_fst.continuousAt.tendsto.comp tableLim
  have nearGram : ∀ᶠ s in l, (data (points s)).1.1.det ≠ 0 := by
    have h := continuous_id.matrix_det.continuousAt.tendsto.comp gramLim
    exact h.eventually (isOpen_ne.mem_nhds nz)
  let mult (v : J → Mat) := reconstructBilinearMultiplication b (data v).1.1 (data v).1.2
  let gen (v : J → Mat) (j : J) := reconstructMatrixFromTraces b (data v).1.1 ((data v).2 j)
  let ordinary := ContinuousLinearMap.mul ℂ Mat
  let δ (s : X) : Bilin := mult (points s) - ordinary
  obtain ⟨mult0,gen0⟩ := wordTraceData_reconstructs_reference b word base words
  have multLim : Tendsto (fun s => mult (points s)) l (𝓝 ordinary) := by
    have h0 : mult base = ordinary := mult0
    rw [← h0]
    exact (continuousAt_reconstructBilinearMultiplication b _ _ nz).tendsto.comp tableLim
  have deltaLim : Tendsto δ l (𝓝 0) := by
    have fixed : Tendsto (fun _ : X => ordinary) l (𝓝 ordinary) := tendsto_const_nhds
    simpa only [sub_self] using! multLim.sub fixed
  have genLim (j : J) : Tendsto (fun s => gen (points s) j) l (𝓝 (base j)) := by
    have h0 : gen base j = base j := gen0 j
    rw [← h0]
    have sndLim : Tendsto (fun s => (data (points s)).2) l (𝓝 (data base).2) :=
      continuous_snd.continuousAt.tendsto.comp dataLim
    have cont : Continuous fun s : J → K → ℂ => s j := continuous_apply j
    have h : Tendsto (fun s => (data (points s)).2 j) l (𝓝 ((data base).2 j)) :=
      cont.continuousAt.tendsto.comp sndLim
    let input (s : X) : Matrix K K ℂ × (K → ℂ) :=
      ((data (points s)).1.1,(data (points s)).2 j)
    let inputBase : Matrix K K ℂ × (K → ℂ) := ((data base).1.1,(data base).2 j)
    let recover (q : Matrix K K ℂ × (K → ℂ)) : Mat :=
      reconstructMatrixFromTraces b q.1 q.2
    have inputLim : Tendsto input l (𝓝 inputBase) := gramLim.prodMk_nhds h
    have recoverAt : ContinuousAt recover inputBase :=
      continuousAt_reconstructMatrixFromTraces b inputBase.1 inputBase.2 nz
    exact Tendsto.comp (f := input) (g := recover) recoverAt.tendsto inputLim
  obtain ⟨repr,repr0,reprCont,near⟩ := exists_continuous_matrix_normalization (Classical.choice ‹Nonempty ι›)
  let normalized (s : X) (j : J) := repr (δ s) (gen (points s) j)
  refine ⟨normalized,?_ ,?_⟩
  · apply tendsto_pi_nhds.2
    intro j
    simpa only [repr0] using! (reprCont (base j)).tendsto.comp (deltaLim.prodMk_nhds (genLim j))
  · filter_upwards [nearGram,deltaLim.eventually near] with s hs hrepr
    let frame := wordFrameEvaluation b (matrixWordValue (points s) ∘ word) hs
    obtain ⟨hm,hg⟩ := wordTraceData_reconstructs b word (points s) hs
    have he : ordinary + δ s = mult (points s) := by
      change ordinary + (mult (points s) - ordinary) = _
      abel
    have hmul (a c : Mat) : frame ((ordinary + δ s) a c) = frame a * frame c := by
      rw [he]
      exact hm a c
    obtain ⟨w,hw⟩ := hrepr frame hmul
    refine ⟨w,fun j => ?_⟩
    exact (hg j).symm.trans (hw (gen (points s) j))

/-- If all word traces converge to those of an irreducible tuple,
there are convergent conjugate representatives. -/
theorem exists_tendsto_conjugateTuple_of_tendsto_traceWords
    {X : Type*} {l : Filter X} (points : X → J → Mat) (base : J → Mat)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → (base j).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤)
    (traces : ∀ w : FreeMonoid J,
      Tendsto (fun s => (matrixWordValue (points s) w).trace) l (𝓝 (matrixWordValue base w).trace)) :
    ∃ representatives : X → J → Mat, Tendsto representatives l (𝓝 base) ∧
      ∀ᶠ s in l, ∃ a : Matˣ, ∀ j, points s j =
        (a : Mat) * representatives s j * (↑a⁻¹ : Mat) := by
  obtain ⟨b,word,words⟩ := exists_matrixWordBasis base irreducible
  let K := Fin (Module.finrank ℂ Mat)
  haveI : Nonempty K := Fin.pos_iff_nonempty.mp Module.finrank_pos
  exact exists_tendsto_conjugateTuple_of_tendsto_wordTraceData points base b word words
    (tendsto_wordTraceData word points base traces)

section DeterminantOne

local notation "H" => determinantOneMatrixUnits ι

/-- Scalar multiplication of a change of basis can make its
determinant one without changing its conjugation action. -/
theorem exists_determinantOne_conjugator (a : Matˣ) :
    ∃ b : H, ∀ x : Mat, (b.val : Mat) * x * (↑b.val⁻¹ : Mat) = (a : Mat) * x * (↑a⁻¹ : Mat) := by
  have nz : (a : Mat).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (a : Mat)).mp a.isUnit)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((a : Mat).det)⁻¹ (Fintype.card_pos (α := ι))
  have det : (c • (a : Mat)).det = 1 := by rw [Matrix.det_smul,hc,inv_mul_cancel₀ nz]
  have isUnitMat : IsUnit (c • (a : Mat)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (det.symm ▸ isUnit_one)
  let b : H := ⟨isUnitMat.unit,by
    apply Units.ext
    change (isUnitMat.unit : Mat).det = 1
    rw [isUnitMat.unit_spec,det]⟩
  have hval : (b.val : Mat) = c • (a : Mat) := isUnitMat.unit_spec
  refine ⟨b,fun x => ?_⟩
  let y := (a : Mat) * x * (↑a⁻¹ : Mat)
  have balance : y * (b.val : Mat) = (b.val : Mat) * x := by
    rw [hval,mul_smul_comm,smul_mul_assoc]
    have cancel : (↑a⁻¹ : Mat) * (a : Mat) = 1 := congrArg Units.val (inv_mul_cancel a)
    change c • ((a : Mat) * x * (↑a⁻¹ : Mat) * (a : Mat)) = c • ((a : Mat) * x)
    rw [mul_assoc ((a : Mat) * x),cancel,mul_one]
  rw [← balance,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

/-- Changing a determinant-one surface tuple by a general linear
conjugator preserves its realization as a surface representation and
its determinant-one conjugation orbit. -/
theorem exists_representedSurface_of_conjugateTuple {g : ℕ}
    (x : RepresentedSurface g H) (y : Fin g × Bool → Mat) (a : Matˣ)
    (ha : ∀ j, ((x.val j).val : Mat) = (a : Mat) * y j * (↑a⁻¹ : Mat)) :
    ∃ z : RepresentedSurface g H, (∀ j, ((z.val j).val : Mat) = y j) ∧
      HitchinSlice.orbitMk (G := H) z = HitchinSlice.orbitMk x := by
  obtain ⟨b,hb⟩ := exists_determinantOne_conjugator a
  refine ⟨b⁻¹ • x,?_,HitchinSlice.orbitMk_eq_of_smul (g := b⁻¹) rfl⟩
  intro j
  have eq : ((x.val j).val : Mat) = (b.val : Mat) * y j * (↑b.val⁻¹ : Mat) :=
    (ha j).trans (hb (y j)).symm
  change (↑b.val⁻¹ : Mat) * ((x.val j).val : Mat) * (b.val : Mat) = y j
  have cancel : (↑b.val⁻¹ : Mat) * (b.val : Mat) = 1 := congrArg Units.val (inv_mul_cancel b.val)
  rw [eq,← mul_assoc (↑b.val⁻¹ : Mat),← mul_assoc (↑b.val⁻¹ : Mat),cancel,one_mul,mul_assoc,cancel,mul_one]

set_option maxHeartbeats 1400000 in
/-- Convergence of all trace words to the traces of an irreducible
determinant-one surface representation gives convergence in the
actual conjugation quotient. -/
theorem tendsto_representedSurface_orbits_of_tendsto_traceWords
    {X : Type*} {l : Filter X} {g : ℕ}
    (points : X → RepresentedSurface g H) (base : RepresentedSurface g H)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → ((base.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤)
    (traces : ∀ w, Tendsto (fun s => representedSurface_traceWord H w (HitchinSlice.orbitMk (points s)))
      l (𝓝 (representedSurface_traceWord H w (HitchinSlice.orbitMk base)))) :
    Tendsto (fun s => HitchinSlice.orbitMk (G := H) (points s)) l
      (𝓝 (HitchinSlice.orbitMk base)) := by
  classical
  let u (s : X) (j : Fin g × Bool) : Mat := ((points s).val j).val
  let v (j : Fin g × Bool) : Mat := (base.val j).val
  obtain ⟨y,near,agree⟩ := exists_tendsto_conjugateTuple_of_tendsto_traceWords u v irreducible
    (fun w => traces w)
  let good (s : X) := ∃ z : RepresentedSurface g H,
    (∀ j, ((z.val j).val : Mat) = y s j) ∧
      HitchinSlice.orbitMk (G := H) z = HitchinSlice.orbitMk (points s)
  have ready : ∀ᶠ s in l, good s := by
    filter_upwards [agree] with s hs
    obtain ⟨a,ha⟩ := hs
    exact exists_representedSurface_of_conjugateTuple (points s) (y s) a ha
  let normalized (s : X) : RepresentedSurface g H := if h : good s then h.choose else base
  have values : ∀ᶠ s in l, ∀ j, (((normalized s).val j).val : Mat) = y s j := by
    filter_upwards [ready] with s h
    simpa only [normalized,dif_pos h] using h.choose_spec.1
  have sameOrbit : ∀ᶠ s in l,
      HitchinSlice.orbitMk (G := H) (normalized s) = HitchinSlice.orbitMk (points s) := by
    filter_upwards [ready] with s h
    simpa only [normalized,dif_pos h] using h.choose_spec.2
  have lim : Tendsto normalized l (𝓝 base) := by
    refine tendsto_subtype_rng.2 ?_
    apply tendsto_pi_nhds.2
    intro j
    refine tendsto_subtype_rng.2 ?_
    apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
    exact ((continuous_apply j).continuousAt.tendsto.comp near).congr'
      (values.mono fun s h => (h j).symm)
  exact (HitchinSlice.continuous_orbitMk.continuousAt.tendsto.comp lim).congr' sameOrbit

/-- The word character of an actual determinant-one surface orbit. -/
def representedSurface_traceCharacter {g : ℕ}
    (q : MulAction.orbitRel.Quotient H (RepresentedSurface g H)) : FreeMonoid (Fin g × Bool) → ℂ :=
  fun w => representedSurface_traceWord H w q

omit [Nonempty ι] in
theorem continuous_representedSurface_traceCharacter {g : ℕ} :
    Continuous (representedSurface_traceCharacter (ι := ι) (g := g)) := by
  apply continuous_pi
  intro w
  change Continuous (representedSurface_traceWord H w)
  unfold representedSurface_traceWord
  apply continuous_quot_lift
  let matrices (z : RepresentedSurface g H) (j : Fin g × Bool) : Mat := (z.val j).val
  have hm : Continuous matrices := by
    apply continuous_pi
    intro j
    exact Units.continuous_val.comp (continuous_subtype_val.comp
      ((continuous_apply j).comp continuous_subtype_val))
  let words : Fin 1 → FreeMonoid (Fin g × Bool) := fun _ => w
  exact (continuous_apply (0 : Fin 1)).comp ((contDiff_matrixTraceCoordinates (ι := ι) words).continuous.comp hm)

/-- The irreducible part of the actual conjugation quotient. -/
def irreducibleRepresentedSurfaceOrbits (g : ℕ) :
    Set (MulAction.orbitRel.Quotient H (RepresentedSurface g H)) :=
  {q | ∃ x : RepresentedSurface g H, HitchinSlice.orbitMk x = q ∧
    ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → ((x.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤}

set_option maxHeartbeats 1400000 in
/-- The actual irreducible determinant-one surface quotient embeds
topologically in the space of word characters. Thus the topology
induced by the traces agrees with the orbit-quotient topology. -/
theorem isEmbedding_irreducibleSurface_traceCharacter (g : ℕ) :
    Topology.IsEmbedding (fun q : irreducibleRepresentedSurfaceOrbits (ι := ι) g =>
      representedSurface_traceCharacter q.val) := by
  let Q := MulAction.orbitRel.Quotient H (RepresentedSurface g H)
  let I := irreducibleRepresentedSurfaceOrbits (ι := ι) g
  let trace (q : I) := representedSurface_traceCharacter q.val
  let lift (q : I) : RepresentedSurface g H := q.property.choose
  have liftOrbit (q : I) : HitchinSlice.orbitMk (G := H) (lift q) = q.val := q.property.choose_spec.1
  have irreducible (q : I) (S : Submodule ℂ (ι → ℂ)) :
      (∀ j v, v ∈ S → (((lift q).val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤ :=
    q.property.choose_spec.2 S
  have continuousTrace : Continuous trace :=
    continuous_representedSurface_traceCharacter.comp continuous_subtype_val
  refine ⟨Topology.isInducing_iff_nhds.2 (fun q => ?_),?_⟩
  · apply le_antisymm
    · exact Filter.map_le_iff_le_comap.mp (continuousTrace.continuousAt (x := q)).tendsto
    · let l := comap trace (𝓝 (trace q))
      have ht : Tendsto trace l (𝓝 (trace q)) := Filter.map_comap_le
      have wordLim (w : FreeMonoid (Fin g × Bool)) :
          Tendsto (fun x : I => representedSurface_traceWord H w (HitchinSlice.orbitMk (lift x)))
            l (𝓝 (representedSurface_traceWord H w (HitchinSlice.orbitMk (lift q)))) := by
        simpa only [liftOrbit,trace,representedSurface_traceCharacter] using!
          (continuous_apply w).continuousAt.tendsto.comp ht
      have h := tendsto_representedSurface_orbits_of_tendsto_traceWords lift (lift q) (irreducible q) wordLim
      have lim : Tendsto (Subtype.val : I → Q) l (𝓝 (q : Q)) := by simpa only [liftOrbit] using h
      exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr lim
  · intro a b eq
    apply Subtype.ext
    rw [← liftOrbit a,← liftOrbit b]
    apply (representedSurface_traceWords_eq_iff_orbit_eq_of_irreducible
      (lift a) (lift b) (irreducible a) (irreducible b)).mp
    intro w
    simpa only [liftOrbit] using! congrFun eq w

end DeterminantOne

end NonlinearHodge.PaperGeometry.RelativeHolonomy
