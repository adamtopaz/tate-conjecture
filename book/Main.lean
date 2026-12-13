import VersoManual
import TateGuide

open Verso.Genre.Manual
open scoped Verso.Output.Html

def config : Config where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  extraFilesHtml := [("guide.css", "guide.css")]
  extraHead := #[{{<link rel="stylesheet" href="guide.css"/>}},
    {{<meta name="description" content="The Tate conjecture for divisor classes over finitely generated fields of characteristic zero, with an account of its formalization in Lean."/>}}]
  rootTocDepth := some 1
  sectionTocDepth := some 1

def main := manualMain (%doc TateGuide) (config := { config with })
